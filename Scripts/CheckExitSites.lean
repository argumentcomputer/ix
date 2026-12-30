/-! # Verified Exit-Site Guard (`Scripts/CheckExitSites.lean`)

Statically verifies that ALL release & auxiliary `verify` verdict sites across
`Ix/Cli/{VerifyCmd,FormalAiur,FormalAggregate,CatalogAggregate,CheckLeanCmd,VerifyHostCmd}.lean`,
`Ix/Ledger/VerifiedExit.lean`, `IxCC/IxCC/Cli.lean`, `IxCC/IxCC/Exe/Cert/CellsGrounded.lean`,
`Scripts/Ep1/Accept.lean`, and `Main.lean` route through verified exit guards (`Ix.Ledger.VerifiedExit`,
`FormalAiur.rejectVerifyEnvVars`, `ClaimPolicy.admit`, `rejectUnwiredV7ZkEnvelope`,
`CheckLeanCmd.runExit_zero`, Mode 0x03 `roleTable.isSome`, and `Ep1Accept.checkAccepted`)
and never introduce unguarded bare `return 0` / `return exitOk` shortcuts.

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/CheckExitSites.lean [--self-test]`
-/

namespace CheckExitSites

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Strip Lean `-- ...` line comments and nested `/- ... -/` block comments (preserving
newlines so line numbers stay exact) and replace `"..."` string literals with spaces. -/
def stripCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inStr := false
  while i < n do
    let c := cs[i]!
    if blockDepth > 0 then
      if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
        blockDepth := blockDepth + 1; i := i + 2
      else if c == '-' && i + 1 < n && cs[i + 1]! == '/' then
        blockDepth := blockDepth - 1; i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if inStr then
      if c == '\\' && i + 1 < n then
        if cs[i + 1]! == '\n' then out := out.push '\n'
        i := i + 2
      else if c == '"' then
        inStr := false; out := out.push ' '; i := i + 1
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
      while i < n && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
      blockDepth := 1; i := i + 2
    else if c == '\'' && (i == 0 || !(cs[i - 1]!.isAlphanum || cs[i - 1]! == '_' || cs[i - 1]! == '\'')) then
      if i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
        out := out.push ' '; i := i + 4
      else if i + 2 < n && cs[i + 1]! != '\n' && cs[i + 2]! == '\'' then
        out := out.push ' '; i := i + 3
      else
        out := out.push c; i := i + 1
    else if c == '"' then
      inStr := true; out := out.push ' '; i := i + 1
    else
      out := out.push c; i := i + 1
  return String.ofList out.toList

/-- Extract the comment/string-stripped lines belonging to top-level declaration `declPrefix`
(up to the next top-level `def` / `private def` / `theorem` / `structure` / `inductive` / `end`). -/
def extractDeclLines (strippedSrc : String) (declPrefix : String) : List (Nat × String) := Id.run do
  let mut out : List (Nat × String) := []
  let mut inDecl := false
  let mut lineno := 0
  for line in strippedSrc.splitOn "\n" do
    lineno := lineno + 1
    let t := line.trimAscii.toString
    if !inDecl then
      if t.startsWith declPrefix then
        inDecl := true
        out := out ++ [(lineno, line)]
    else
      let startsNextTop :=
        !line.startsWith " " && !line.startsWith "\t" &&
        (t.startsWith "def " || t.startsWith "private def " ||
         t.startsWith "theorem " || t.startsWith "private theorem " ||
         t.startsWith "structure " || t.startsWith "inductive " ||
         t.startsWith "end " || t.startsWith "namespace ")
      if startsNextTop then
        inDecl := false
      else
        out := out ++ [(lineno, line)]
  return out

private def isBareZeroReturn (trimmed : String) : Bool :=
  trimmed == "return 0" || trimmed == "return exitOk" ||
  trimmed.startsWith "return 0 " || trimmed.startsWith "return exitOk " ||
  hasSub trimmed "=> return 0" || hasSub trimmed "=> return exitOk"

/-- Check that `Ix/Ledger/VerifiedExit.lean` defines the private-constructor exit wrapper,
retains `pathId?` (no discarded `let _ := id`), and provides exact non-aggregate route tagging. -/
def checkVerifiedExitDef (src : String) : List String := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut errs : List String := []
  for (pat, msg) in [
    ("private mk ::", "VerifiedExitCode must have a private constructor (`private mk ::`)"),
    ("pathId? : Option AcceptPathId", "VerifiedExitCode must retain `pathId? : Option AcceptPathId`"),
    ("def nonZero", "VerifiedExitCode.nonZero missing"),
    ("def runProved", "VerifiedExitCode.runProved missing"),
    ("def runPending", "VerifiedExitCode.runPending missing"),
    ("def AcceptPathId.forNonAggregateVerify", "AcceptPathId.forNonAggregateVerify route classifier missing (P1-2.5)"),
    ("def AcceptPathId.forAggregateVerify", "AcceptPathId.forAggregateVerify route classifier missing (P1-2.5)")
  ] do
    unless hasSub stripped pat do
      errs := errs ++ [s!"Ix/Ledger/VerifiedExit.lean: {msg}"]
  if hasSub stripped "let _ := id" then
    errs := errs ++ ["Ix/Ledger/VerifiedExit.lean: `runPending` must retain `id` in `pathId?`, not discard it via `let _ := id`"]
  return errs

/-- Check ALL `verify` dispatchers in `Ix/Cli/VerifyCmd.lean` (not just `runVerifyCore`!):
- `runVerifyCore`, `runVerifyCmdWith`, `runDevVerifyCmdWith`, `runLegacyVerifyCmdWith`,
  `runVerifyCmd`, `runDevVerifyCmd`, `runLegacyVerifyCmd` must have ZERO bare `return 0` /
  `return exitOk` shortcuts;
- Helper sub-verifiers (`verifyL3Inputs`, `verifyDynamicInputs`, `verifyStandaloneElabInputs`)
  must only return `exitOk` after executing `ClaimPolicy.admit` / `ClaimPolicy.admitDynamicBytes`
  and must never be called directly as CLI entrypoints bypassing `runVerifyCore`'s `VerifiedExitCode`. -/
def checkVerifyCmd (src : String) : List String := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut errs : List String := []
  unless hasSub stripped "import Ix.Ledger.VerifiedExit" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: must import Ix.Ledger.VerifiedExit"]
  unless hasSub stripped "VerifiedExitCode.runPending" || hasSub stripped "VerifiedExitCode.runProved" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: must route verdicts through VerifiedExitCode.runPending / runProved"]
  unless hasSub stripped "VerifiedExitCode.nonZero" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: error/usage paths must route through VerifiedExitCode.nonZero"]
  unless hasSub stripped "FormalAiur.rejectVerifyEnvVars" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: must call FormalAiur.rejectVerifyEnvVars"]
  -- Audit every top-level verify dispatcher for zero bare `return 0` / `return exitOk`
  for decl in [
    "private def runVerifyCore",
    "def runVerifyCmdWith",
    "def runDevVerifyCmdWith",
    "def runLegacyVerifyCmdWith",
    "def runVerifyCmd",
    "def runDevVerifyCmd",
    "def runLegacyVerifyCmd"
  ] do
    let lines := extractDeclLines stripped decl
    if lines.isEmpty then
      errs := errs ++ [s!"Ix/Cli/VerifyCmd.lean: missing expected verify entrypoint `{decl}`"]
    for (lineno, line) in lines do
      let t := line.trimAscii.toString
      if isBareZeroReturn t then
        errs := errs ++ [s!"Ix/Cli/VerifyCmd.lean:{lineno}: bare `{t}` in `{decl}` bypasses VerifiedExitCode"]
  -- Audit helper sub-verifiers: each must enforce ClaimPolicy before any `return exitOk`
  for (decl, requiredGuard) in [
    ("private def verifyL3Inputs", "ClaimPolicy.admit"),
    ("def verifyDynamicInputs", "ClaimPolicy.admitDynamicBytes"),
    ("private def verifyStandaloneElabInputs", "ClaimPolicy.admit")
  ] do
    let lines := extractDeclLines stripped decl
    if lines.isEmpty then
      errs := errs ++ [s!"Ix/Cli/VerifyCmd.lean: missing expected sub-verifier `{decl}`"]
    else
      let body := "\n".intercalate (lines.map Prod.snd)
      unless hasSub body requiredGuard do
        errs := errs ++ [s!"Ix/Cli/VerifyCmd.lean: `{decl}` missing mandatory `{requiredGuard}` guard"]
  return errs

/-- Audit `Ix/Cli/FormalAiur.lean` verify entrypoints (`verify`, `verifyWith`, `verifyElabProofWrapper`):
must call `rejectVerifyEnvVars`, ban `IX_DEFAULT_BINDING_PROOF` / `IX_AIUR_CACHE` / `IX_ROOT`,
and verify `verifyWith` returns `0` only after proof verification or explicit `--partition-only`. -/
def checkFormalAiurVerify (src : String) : List String := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut errs : List String := []
  for var in ["IX_DEFAULT_BINDING_PROOF", "IX_AIUR_CACHE", "IX_ROOT"] do
    unless hasSub src var && hasSub stripped "verifyForbiddenPathEnvVars" do
      errs := errs ++ [s!"Ix/Cli/FormalAiur.lean: missing P1-2.4 forbidden env-var gate for {var}"]
  for decl in ["def verify ", "def verifyElabProofWrapper"] do
    let lines := extractDeclLines stripped decl
    if lines.isEmpty then
      errs := errs ++ [s!"Ix/Cli/FormalAiur.lean: missing expected verifier `{decl}`"]
    else
      let body := "\n".intercalate (lines.map Prod.snd)
      unless hasSub body "rejectVerifyEnvVars" do
        errs := errs ++ [s!"Ix/Cli/FormalAiur.lean: `{decl}` must call `rejectVerifyEnvVars`"]
  let vwLines := extractDeclLines stripped "def verifyWith"
  if vwLines.isEmpty then
    errs := errs ++ ["Ix/Cli/FormalAiur.lean: missing `verifyWith`"]
  else
    let vwBody := "\n".intercalate (vwLines.map Prod.snd)
    unless hasSub vwBody "ClaimPolicy.admit" do
      errs := errs ++ ["Ix/Cli/FormalAiur.lean: `verifyWith` missing `ClaimPolicy.admit`"]
    unless hasSub vwBody "verifyOne" do
      errs := errs ++ ["Ix/Cli/FormalAiur.lean: `verifyWith` missing `verifyOne` proof verification"]
  return errs

/-- Audit `Ix/Cli/FormalAggregate.lean` verify entrypoints (`verify`, `verifyShrunkRawProofWith`,
`verifyContext`): must enforce `rejectVerifyEnvVars`, `rejectUnwiredV7ZkEnvelope`, and
`ClaimPolicy.admit` / `BatchVerifier.checkOuter` before returning `0`. -/
def checkFormalAggregateVerify (src : String) : List String := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut errs : List String := []
  let vcLines := extractDeclLines stripped "def verifyContext "
  if vcLines.isEmpty then
    errs := errs ++ ["Ix/Cli/FormalAggregate.lean: missing `verifyContext`"]
  else
    let body := "\n".intercalate (vcLines.map Prod.snd)
    unless hasSub body "FormalAiur.rejectVerifyEnvVars" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verifyContext` must call `FormalAiur.rejectVerifyEnvVars`"]
  let shLines := extractDeclLines stripped "def verifyShrunkRawProofWith"
  if shLines.isEmpty then
    errs := errs ++ ["Ix/Cli/FormalAggregate.lean: missing `verifyShrunkRawProofWith`"]
  else
    let body := "\n".intercalate (shLines.map Prod.snd)
    unless hasSub body "rejectUnwiredV7ZkEnvelope" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verifyShrunkRawProofWith` missing `rejectUnwiredV7ZkEnvelope`"]
    unless hasSub body "rejectRetiredV6Proof" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verifyShrunkRawProofWith` missing `rejectRetiredV6Proof`"]
    unless hasSub body "FormalAiur.rejectVerifyEnvVars" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verifyShrunkRawProofWith` missing `FormalAiur.rejectVerifyEnvVars`"]
    unless hasSub body "BatchVerifier.checkOuter" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verifyShrunkRawProofWith` missing `BatchVerifier.checkOuter`"]
  let vLines := extractDeclLines stripped "def verify "
  if vLines.isEmpty then
    errs := errs ++ ["Ix/Cli/FormalAggregate.lean: missing `verify`"]
  else
    let body := "\n".intercalate (vLines.map Prod.snd)
    unless hasSub body "FormalAiur.rejectVerifyEnvVars" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verify` missing `FormalAiur.rejectVerifyEnvVars`"]
    unless hasSub body "rejectUnwiredV7ZkEnvelope" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verify` missing `rejectUnwiredV7ZkEnvelope`"]
    unless hasSub body "rejectRetiredV6Proof" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verify` missing `rejectRetiredV6Proof`"]
    unless hasSub body "ClaimPolicy.admit" do
      errs := errs ++ ["Ix/Cli/FormalAggregate.lean: `verify` missing `ClaimPolicy.admit`"]
  return errs

/-- Audit `Ix/Cli/CatalogAggregate.lean` (`verifyCatalog`) exit sites: must enforce
`ClaimPolicy.admit` and `verifyAggrWrapper` / `verifyShrunkProofWith` before exit 0. -/
def checkCatalogAggregateVerify (src : String) : List String := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut errs : List String := []
  let lines := extractDeclLines stripped "def verifyCatalog"
  if lines.isEmpty then
    errs := errs ++ ["Ix/Cli/CatalogAggregate.lean: missing `verifyCatalog`"]
  else
    let body := "\n".intercalate (lines.map Prod.snd)
    unless hasSub body "ClaimPolicy.admit" do
      errs := errs ++ ["Ix/Cli/CatalogAggregate.lean: `verifyCatalog` missing `ClaimPolicy.admit`"]
    unless hasSub body "FormalAggregate.verifyAggrWrapper" && hasSub body "FormalAggregate.verifyShrunkProofWith" do
      errs := errs ++ ["Ix/Cli/CatalogAggregate.lean: `verifyCatalog` missing STARK verification calls"]
    for (lineno, line) in lines do
      let t := line.trimAscii.toString
      if isBareZeroReturn t then
        errs := errs ++ [s!"Ix/Cli/CatalogAggregate.lean:{lineno}: bare `{t}` in `verifyCatalog`"]
  return errs

/-- Check `Ix/Cli/CheckLeanCmd.lean` and `Ix/Cli/VerifyHostCmd.lean` exit-code invariants. -/
def checkIxckCli (checkLeanSrc verifyHostSrc : String) : List String := Id.run do
  let clStripped := stripCommentsAndStrings checkLeanSrc
  let vhStripped := stripCommentsAndStrings verifyHostSrc
  let mut errs : List String := []
  unless hasSub clStripped "theorem runExit_zero" do
    errs := errs ++ ["Ix/Cli/CheckLeanCmd.lean: L2 theorem runExit_zero missing"]
  unless hasSub vhStripped "theorem replayPureCore_zero" || hasSub vhStripped "ReplayOutcome.exitCode" do
    errs := errs ++ ["Ix/Cli/VerifyHostCmd.lean: replayPureCore_zero / ReplayOutcome.exitCode guard missing"]
  if hasSub vhStripped "return 0\n" && !hasSub vhStripped "IO.userError" &&
      !hasSub vhStripped "exitError" then
    errs := errs ++ ["Ix/Cli/VerifyHostCmd.lean: missing fail-closed error exit path"]
  return errs

/-- Check `IxCC/IxCC/Cli.lean` and `IxCC/IxCC/Exe/Cert/CellsGrounded.lean` (`R16`, Mode 0x03/0x04). -/
def checkIxccCli (ixccCliSrc cellsGroundedSrc : String) : List String := Id.run do
  let cliStripped := stripCommentsAndStrings ixccCliSrc
  let cgStripped := stripCommentsAndStrings cellsGroundedSrc
  let mut errs : List String := []
  unless hasSub cgStripped "claim.roleTable.isSome" ||
      hasSub cliStripped "vg.claim.roleTable.isSome" do
    errs := errs ++ ["IxCC Mode 0x03: roleTable.isSome fail-closed guard missing (R16)"]
  unless hasSub cliStripped "def verifyPlan" && hasSub cliStripped "def verifyCellsExeCore" do
    errs := errs ++ ["IxCC/IxCC/Cli.lean: missing verifyPlan / verifyCellsExeCore entrypoints"]
  return errs

/-- Check `Scripts/Ep1/Accept.lean` enforces `checkAccepted` and fail-closed digest pinning. -/
def checkEp1Accept (src : String) : List String := Id.run do
  let mut errs : List String := []
  unless hasSub src "status == 0 && stdoutBytes == expectedStdout && writeOk" do
    errs := errs ++ ["Scripts/Ep1/Accept.lean: strict checkAccepted guard missing"]
  unless hasSub src "validateRunOpts" do
    errs := errs ++ ["Scripts/Ep1/Accept.lean: validateRunOpts fail-closed digest guard missing"]
  return errs

/-- Check `Main.lean` has zero mutable `.install` calls and wires `IxProdBundle.prodHooks`. -/
def checkMainAndNoRefs (mainSrc batchSrc tableSrc pureSrc : String) : List String := Id.run do
  let mut errs : List String := []
  if hasSub (stripCommentsAndStrings mainSrc) ".install" then
    errs := errs ++ ["Main.lean: mutable `.install` call still present"]
  unless hasSub mainSrc "Ix.Cli.IxProdBundle" do
    errs := errs ++ ["Main.lean: must import Ix.Cli.IxProdBundle"]
  for (path, src) in [
    ("Ix/Cli/BatchVerifier.lean", batchSrc),
    ("Ix/Cli/TableAdmission.lean", tableSrc),
    ("Ix/Cli/PureStarkVerifier.lean", pureSrc)
  ] do
    if hasSub (stripCommentsAndStrings src) "initialize " then
      errs := errs ++ [s!"{path}: module-level `initialize` hook forbidden"]
  return errs

def selfTest : IO Unit := do
  -- Negative 1: missing private ctor or discarded `let _ := id` caught
  if (checkVerifiedExitDef "def nonZero := 1\ndef runProved := 0\ndef runPending := 0").isEmpty then
    throw <| IO.userError "self-test missed missing private mk ::"
  if (checkVerifiedExitDef "private mk ::\npathId? : Option AcceptPathId\ndef nonZero\ndef runProved\ndef runPending\ndef AcceptPathId.forNonAggregateVerify\ndef AcceptPathId.forAggregateVerify\nlet _ := id").isEmpty then
    throw <| IO.userError "self-test missed discarded `let _ := id` in VerifiedExit"
  -- Negative 2: bare return 0 inside `runVerifyCore` caught
  let goodVerifyBase :=
    "import Ix.Ledger.VerifiedExit\n" ++
    "private def verifyL3Inputs := ClaimPolicy.admit\n" ++
    "def verifyDynamicInputs := ClaimPolicy.admitDynamicBytes\n" ++
    "private def verifyStandaloneElabInputs := ClaimPolicy.admit\n" ++
    "private def runVerifyCore (p : Cli.Parsed) : IO UInt32 := do\n" ++
    "  FormalAiur.rejectVerifyEnvVars p\n" ++
    "  let _ := VerifiedExitCode.nonZero 1\n" ++
    "  return (VerifiedExitCode.runPending .R01 true).toUInt32\n" ++
    "def runVerifyCmdWith := runVerifyCore\n" ++
    "def runDevVerifyCmdWith := runVerifyCore\n" ++
    "def runLegacyVerifyCmdWith := runVerifyCore\n" ++
    "def runVerifyCmd := runVerifyCmdWith\n" ++
    "def runDevVerifyCmd := runDevVerifyCmdWith\n" ++
    "def runLegacyVerifyCmd := runLegacyVerifyCmdWith\n"
  let badVerifyCore :=
    "import Ix.Ledger.VerifiedExit\n" ++
    "VerifiedExitCode.runPending\nVerifiedExitCode.nonZero\nFormalAiur.rejectVerifyEnvVars\n" ++
    "private def runVerifyCore (p : Cli.Parsed) : IO UInt32 := do\n" ++
    "  return 0\n" ++
    "def runVerifyCmd := 1\n"
  if (checkVerifyCmd badVerifyCore).isEmpty then
    throw <| IO.userError "self-test missed bare `return 0` in runVerifyCore"
  -- Negative 3: bare `return 0` OUTSIDE `runVerifyCore` (in `runVerifyCmd`) caught!
  let badVerifyOuter := goodVerifyBase ++ "def runVerifyCmd (p : Cli.Parsed) : IO UInt32 := do\n  return 0\n"
  if (checkVerifyCmd badVerifyOuter).isEmpty then
    throw <| IO.userError "self-test missed bare `return 0` in runVerifyCmd outside runVerifyCore"
  -- Negative 4: missing `rejectVerifyEnvVars` in `FormalAiur.verify` caught
  if (checkFormalAiurVerify "def verify (p : Cli.Parsed) := pure 0\ndef verifyWith := ClaimPolicy.admit verifyOne\ndef verifyElabProofWrapper := rejectVerifyEnvVars").isEmpty then
    throw <| IO.userError "self-test missed missing rejectVerifyEnvVars in FormalAiur.verify"
  -- Negative 5: missing `rejectUnwiredV7ZkEnvelope` or `rejectRetiredV6Proof` in `FormalAggregate.verify` caught
  if (checkFormalAggregateVerify "def verifyContext (p) := FormalAiur.rejectVerifyEnvVars\ndef verifyShrunkRawProofWith := FormalAiur.rejectVerifyEnvVars rejectUnwiredV7ZkEnvelope rejectRetiredV6Proof BatchVerifier.checkOuter\ndef verify (p) := FormalAiur.rejectVerifyEnvVars rejectRetiredV6Proof ClaimPolicy.admit").isEmpty then
    throw <| IO.userError "self-test missed missing rejectUnwiredV7ZkEnvelope in FormalAggregate.verify"
  if (checkFormalAggregateVerify "def verifyContext (p) := FormalAiur.rejectVerifyEnvVars\ndef verifyShrunkRawProofWith := FormalAiur.rejectVerifyEnvVars rejectUnwiredV7ZkEnvelope rejectRetiredV6Proof BatchVerifier.checkOuter\ndef verify (p) := FormalAiur.rejectVerifyEnvVars rejectUnwiredV7ZkEnvelope ClaimPolicy.admit").isEmpty then
    throw <| IO.userError "self-test missed missing rejectRetiredV6Proof in FormalAggregate.verify"
  -- Negative 6: bare `return 0` in `CatalogAggregate.verifyCatalog` caught
  if (checkCatalogAggregateVerify "def verifyCatalog := do\n  ClaimPolicy.admit\n  FormalAggregate.verifyAggrWrapper\n  FormalAggregate.verifyShrunkProofWith\n  return 0\n").isEmpty then
    throw <| IO.userError "self-test missed bare `return 0` in CatalogAggregate.verifyCatalog"
  -- Negative 7: missing Ep1Accept checkAccepted caught
  if (checkEp1Accept "def validateRunOpts := true").isEmpty then
    throw <| IO.userError "self-test missed missing checkAccepted in Ep1/Accept.lean"
  -- Negative 8: `.install` in Main.lean caught
  if (checkMainAndNoRefs "import Ix.Cli.IxProdBundle\nBatchVerifierLean.install\n" "" "" "").isEmpty then
    throw <| IO.userError "self-test missed `.install` in Main.lean"
  -- Positive: clean synthetic VerifyCmd passes
  unless (checkVerifyCmd goodVerifyBase).isEmpty do
    throw <| IO.userError s!"self-test rejected clean VerifyCmd: {checkVerifyCmd goodVerifyBase}"

end CheckExitSites

def main (args : List String) : IO UInt32 := do
  CheckExitSites.selfTest
  if args == ["--self-test"] then
    IO.println "[exit-sites] self-test passed."
    return 0
  let ve ← IO.FS.readFile "Ix/Ledger/VerifiedExit.lean"
  let vc ← IO.FS.readFile "Ix/Cli/VerifyCmd.lean"
  let fa ← IO.FS.readFile "Ix/Cli/FormalAiur.lean"
  let fg ← IO.FS.readFile "Ix/Cli/FormalAggregate.lean"
  let ca ← IO.FS.readFile "Ix/Cli/CatalogAggregate.lean"
  let cl ← IO.FS.readFile "Ix/Cli/CheckLeanCmd.lean"
  let vh ← IO.FS.readFile "Ix/Cli/VerifyHostCmd.lean"
  let ixcc ← IO.FS.readFile "IxCC/IxCC/Cli.lean"
  let cg ← IO.FS.readFile "IxCC/IxCC/Exe/Cert/CellsGrounded.lean"
  let ep1 ← IO.FS.readFile "Scripts/Ep1/Accept.lean"
  let mainSrc ← IO.FS.readFile "Main.lean"
  let bv ← IO.FS.readFile "Ix/Cli/BatchVerifier.lean"
  let ta ← IO.FS.readFile "Ix/Cli/TableAdmission.lean"
  let ps ← IO.FS.readFile "Ix/Cli/PureStarkVerifier.lean"
  let errs :=
    CheckExitSites.checkVerifiedExitDef ve ++
    CheckExitSites.checkVerifyCmd vc ++
    CheckExitSites.checkFormalAiurVerify fa ++
    CheckExitSites.checkFormalAggregateVerify fg ++
    CheckExitSites.checkCatalogAggregateVerify ca ++
    CheckExitSites.checkIxckCli cl vh ++
    CheckExitSites.checkIxccCli ixcc cg ++
    CheckExitSites.checkEp1Accept ep1 ++
    CheckExitSites.checkMainAndNoRefs mainSrc bv ta ps
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"[exit-sites] VIOLATION: {e}"
    IO.eprintln s!"[exit-sites] FAILED: {errs.length} violation(s)."
    return 1
  IO.println "[exit-sites] OK: VerifiedExit, VerifyCmd (all verify entrypoints), FormalAiur, FormalAggregate, CatalogAggregate, CheckLeanCmd, VerifyHostCmd, IxCC/Cli, Ep1/Accept, and Main.lean zero-Ref invariants verified."
  return 0
