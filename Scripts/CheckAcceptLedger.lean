import Ix.Ledger.AcceptPaths

/-! # Honest 84-Accept-Path Ledger & Soundness-Gap Ceiling Gate (`Scripts/CheckAcceptLedger.lean`)

Runs fail-closed validation of `Ix.Ledger.AcceptPaths`:
1. Structural bijection `R01`..`R84` via `validateLedger`;
2. Strict separation of `.unprovedGlue` (CLI/IO exit plumbing only) from explicit open
   soundness gaps (`traceLevelOnly`, `openRecursiveLeafExtract`, `openTranslatorSim`,
   `openPinnedKeyCheck`, `openQromExtractorBridge`), enforcing ZERO open soundness gaps on
   every `.proved` release row;
3. Explicit ceiling verification for `.partialProof`, `.unprovedGlue`, and every open
   soundness hypothesis class;
4. Explicit `P2-3` default-flag scope disclosure on `R56` (`allowPartial = false,
   defaultRoles = true, binderData = .inline`).

Usage:
  `lake env lean --run Scripts/CheckAcceptLedger.lean` -/

open Ix.Ledger.AcceptPaths

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

def main : IO UInt32 := do
  let summary ← match validateLedger with
    | .ok s => pure s
    | .error err =>
      IO.eprintln s!"[check-accept-ledger] FAIL: validateLedger error: {err}"
      return 1

  let mut errs : Array String := #[]

  if !noProvedForbiddenHyps then
    errs := errs.push "noProvedForbiddenHyps failed: a .proved row retains an open soundness gap"

  -- Verify every .proved row has zero open soundness gaps and every .partialProof row
  -- honestly declares at least one open soundness gap + explanation.
  for e in acceptPaths do
    match e.theoremStatus with
    | .proved _ hyps =>
      for h in hyps do
        if h.isOpenSoundnessGap then
          errs := errs.push s!"{e.id}: .proved row carries open soundness gap `{repr h}`"
    | .partialProof thms hyps note =>
      if thms.isEmpty then
        errs := errs.push s!"{e.id}: .partialProof row cites no theorems"
      if !hyps.any HypClass.isOpenSoundnessGap then
        errs := errs.push s!"{e.id}: .partialProof row carries no open soundness gap tag"
      if note.trimAscii.isEmpty then
        errs := errs.push s!"{e.id}: .partialProof row has empty note"
    | _ => pure ()

  -- Verify P2-3: R56 explicitly documents default compileAndFinalize flag scope.
  match findById? "R56" with
  | none => errs := errs.push "missing R56 entry"
  | some r56 =>
    for req in #["allowPartial = false", "defaultRoles = true", "binderData = .inline"] do
      unless hasSubstr r56.command req do
        errs := errs.push s!"R56: missing default-flag scope documentation `{req}`"

  -- Verify Pass-4 P1-2: R23 (`ix verify --allow-custom-literal-support --binding-proof B P`)
  -- is honestly classified as `.partialProof` with `.openPolicyBridge` (never `.proved`).
  match findById? "R23" with
  | none => errs := errs.push "missing R23 entry"
  | some r23 =>
    match r23.theoremStatus with
    | .partialProof _ hyps _ =>
      unless hyps.contains .openPolicyBridge && hyps.contains .openTranslatorSim &&
          hyps.contains .openPinnedKeyCheck do
        errs := errs.push "R23: .partialProof must carry .openPolicyBridge, .openTranslatorSim, and .openPinnedKeyCheck"
    | _ =>
      errs := errs.push "R23: release STARK path must be classified as .partialProof (Pass-4 P1-2)"

  -- Verify all monotonic ceilings.
  let checks : Array (String × Nat × Nat) := #[
    ("pendingRelease", countPendingRelease, maxPendingRelease),
    ("zkInProgress", countZkInProgress, maxZkInProgress),
    ("partialProofRelease", countPartialProofRelease, maxPartialProofRelease),
    ("hyp.recursionAssumption", countHyp .recursionAssumption, maxHypRecursion),
    ("hyp.offlineFact", countHyp .offlineFact, maxHypOffline),
    ("hyp.unprovedGlue", countHyp .unprovedGlue, maxHypUnprovedGlue),
    ("proved.unprovedGlue", countProvedHyp .unprovedGlue, maxProvedHypUnprovedGlue),
    ("hyp.traceLevelOnly", countHyp .traceLevelOnly, maxHypTraceLevelOnly),
    ("hyp.openRecursiveLeafExtract", countHyp .openRecursiveLeafExtract, maxHypOpenRecursiveLeafExtract),
    ("hyp.openTranslatorSim", countHyp .openTranslatorSim, maxHypOpenTranslatorSim),
    ("hyp.openPinnedKeyCheck", countHyp .openPinnedKeyCheck, maxHypOpenPinnedKeyCheck),
    ("hyp.openQromExtractorBridge", countHyp .openQromExtractorBridge, maxHypOpenQromExtractorBridge),
    ("hyp.openPolicyBridge", countHyp .openPolicyBridge, maxHypOpenPolicyBridge),
    ("proved.traceLevelOnly", countProvedHyp .traceLevelOnly, 0),
    ("proved.openRecursiveLeafExtract", countProvedHyp .openRecursiveLeafExtract, 0),
    ("proved.openTranslatorSim", countProvedHyp .openTranslatorSim, 0),
    ("proved.openPinnedKeyCheck", countProvedHyp .openPinnedKeyCheck, 0),
    ("proved.openQromExtractorBridge", countProvedHyp .openQromExtractorBridge, 0),
    ("proved.openPolicyBridge", countProvedHyp .openPolicyBridge, 0)
  ]
  for (label, actual, ceil) in checks do
    if actual > ceil then
      errs := errs.push s!"ceiling exceeded for `{label}`: {actual} > {ceil}"

  if !errs.isEmpty then
    for err in errs do
      IO.eprintln s!"[check-accept-ledger] FAIL: {err}"
    return 1

  IO.println s!"[check-accept-ledger] OK: {summary.total} paths ({summary.releaseCount} release: {summary.provedReleaseCount} proved, {summary.partialProofReleaseCount} partialProof, {summary.pendingReleaseCount} pendingTracks, {summary.zkInProgressCount} zkInProgress; {summary.devCount} dev, {summary.relabelCount} relabel, {summary.removeCount} remove)"
  IO.println "Ceilings:"
  for (label, actual, ceil) in checks do
    IO.println s!"  {label}: {actual} / {ceil}"
  return 0
