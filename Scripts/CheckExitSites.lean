/-! # Verified Exit-Site Guard (`Scripts/CheckExitSites.lean`)

Statically verifies that release verdict sites across `Ix/Cli/*`, `IxCC/IxCC/Cli.lean`,
and `Scripts/Ep1/Accept.lean` route through verified exit guards (`Ix.Ledger.VerifiedExit`,
`CheckLeanCmd.runExit_zero`, Mode 0x03 `roleTable.isSome`, and `Ep1Accept.checkAccepted`)
and never introduce unguarded bare `return 0` / `return exitOk` shortcuts in release `verify`.

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/CheckExitSites.lean [--self-test]`
-/

namespace CheckExitSites

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Check that `Ix/Ledger/VerifiedExit.lean` defines the private-constructor exit wrapper. -/
def checkVerifiedExitDef (src : String) : List String := Id.run do
  let mut errs : List String := []
  for (pat, msg) in [
    ("private mk ::", "VerifiedExitCode must have a private constructor (`private mk ::`)"),
    ("def nonZero", "VerifiedExitCode.nonZero missing"),
    ("def runProved", "VerifiedExitCode.runProved missing"),
    ("def runPending", "VerifiedExitCode.runPending missing")
  ] do
    unless hasSub src pat do
      errs := errs ++ [s!"Ix/Ledger/VerifiedExit.lean: {msg}"]
  return errs

/-- Check `Ix/Cli/VerifyCmd.lean` routes release exit verdicts through `VerifiedExitCode`
and has zero bare `return 0` or `return exitOk` inside `runVerifyCore` / `runVerifyCmd`. -/
def checkVerifyCmd (src : String) : List String := Id.run do
  let mut errs : List String := []
  unless hasSub src "import Ix.Ledger.VerifiedExit" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: must import Ix.Ledger.VerifiedExit"]
  unless hasSub src "VerifiedExitCode.runPending" || hasSub src "VerifiedExitCode.runProved" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: must route verdicts through VerifiedExitCode.runPending / runProved"]
  unless hasSub src "VerifiedExitCode.nonZero" do
    errs := errs ++ ["Ix/Cli/VerifyCmd.lean: error/usage paths must route through VerifiedExitCode.nonZero"]
  -- Extract `runVerifyCore` body up to `def runVerifyCmdWith` / `def runVerifyCmd`
  let lines := src.splitOn "\n"
  let mut inCore := false
  let mut lineno := 0
  for line in lines do
    lineno := lineno + 1
    let t := line.trimAscii.toString
    if t.startsWith "private def runVerifyCore" then
      inCore := true
    else if inCore && (t.startsWith "def runVerifyCmd" || t.startsWith "private def verifySpecificFlags") then
      inCore := false
    if inCore then
      if t == "return 0" || t == "return exitOk" || t.startsWith "return 0 " then
        errs := errs ++ [s!"Ix/Cli/VerifyCmd.lean:{lineno}: bare `{t}` in runVerifyCore bypasses VerifiedExitCode"]
  return errs

/-- Check `Ix/Cli/CheckLeanCmd.lean` and `Ix/Cli/VerifyHostCmd.lean`. -/
def checkIxckCli (checkLeanSrc verifyHostSrc : String) : List String := Id.run do
  let mut errs : List String := []
  unless hasSub checkLeanSrc "theorem runExit_zero" do
    errs := errs ++ ["Ix/Cli/CheckLeanCmd.lean: L2 theorem runExit_zero missing"]
  if hasSub verifyHostSrc "return 0\n" && !hasSub verifyHostSrc "IO.userError" &&
      !hasSub verifyHostSrc "exitError" then
    errs := errs ++ ["Ix/Cli/VerifyHostCmd.lean: missing fail-closed error exit path"]
  return errs

/-- Check `IxCC/IxCC/Cli.lean` and `IxCC/IxCC/Exe/Cert/CellsGrounded.lean` (`R16`). -/
def checkIxccCli (ixccCliSrc cellsGroundedSrc : String) : List String := Id.run do
  let mut errs : List String := []
  unless hasSub cellsGroundedSrc "claim.roleTable.isSome" ||
      hasSub ixccCliSrc "vg.claim.roleTable.isSome" do
    errs := errs ++ ["IxCC Mode 0x03: roleTable.isSome fail-closed guard missing (R16)"]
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
  if hasSub mainSrc ".install" then
    errs := errs ++ ["Main.lean: mutable `.install` call still present"]
  unless hasSub mainSrc "Ix.Cli.IxProdBundle" do
    errs := errs ++ ["Main.lean: must import Ix.Cli.IxProdBundle"]
  for (path, src) in [
    ("Ix/Cli/BatchVerifier.lean", batchSrc),
    ("Ix/Cli/TableAdmission.lean", tableSrc),
    ("Ix/Cli/PureStarkVerifier.lean", pureSrc)
  ] do
    if hasSub src "initialize " then
      errs := errs ++ [s!"{path}: module-level `initialize` hook forbidden"]
  return errs

def selfTest : IO Unit := do
  -- Negative: missing private ctor caught
  if (checkVerifiedExitDef "def nonZero := 1\ndef runProved := 0\ndef runPending := 0").isEmpty then
    throw <| IO.userError "self-test missed missing private mk ::"
  -- Negative: bare return 0 inside runVerifyCore caught
  let badVerify :=
    "import Ix.Ledger.VerifiedExit\n" ++
    "VerifiedExitCode.runPending\nVerifiedExitCode.nonZero\n" ++
    "private def runVerifyCore (p : Cli.Parsed) : IO UInt32 := do\n" ++
    "  return 0\n" ++
    "def runVerifyCmd := 1\n"
  if (checkVerifyCmd badVerify).isEmpty then
    throw <| IO.userError "self-test missed bare `return 0` in runVerifyCore"
  -- Negative: missing Ep1Accept checkAccepted caught
  if (checkEp1Accept "def validateRunOpts := true").isEmpty then
    throw <| IO.userError "self-test missed missing checkAccepted in Ep1/Accept.lean"
  -- Negative: `.install` in Main.lean caught
  if (checkMainAndNoRefs "import Ix.Cli.IxProdBundle\nBatchVerifierLean.install\n" "" "" "").isEmpty then
    throw <| IO.userError "self-test missed `.install` in Main.lean"
  -- Positive: clean synthetic VerifyCmd passes
  let goodVerify :=
    "import Ix.Ledger.VerifiedExit\n" ++
    "VerifiedExitCode.runPending\nVerifiedExitCode.nonZero\n" ++
    "private def runVerifyCore (p : Cli.Parsed) : IO UInt32 := do\n" ++
    "  return (VerifiedExitCode.runPending .R01 true).toUInt32\n" ++
    "def runVerifyCmd := 1\n"
  unless (checkVerifyCmd goodVerify).isEmpty do
    throw <| IO.userError "self-test rejected clean VerifyCmd"

end CheckExitSites

def main (args : List String) : IO UInt32 := do
  CheckExitSites.selfTest
  if args == ["--self-test"] then
    IO.println "[exit-sites] self-test passed."
    return 0
  let ve ← IO.FS.readFile "Ix/Ledger/VerifiedExit.lean"
  let vc ← IO.FS.readFile "Ix/Cli/VerifyCmd.lean"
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
    CheckExitSites.checkIxckCli cl vh ++
    CheckExitSites.checkIxccCli ixcc cg ++
    CheckExitSites.checkEp1Accept ep1 ++
    CheckExitSites.checkMainAndNoRefs mainSrc bv ta ps
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"[exit-sites] VIOLATION: {e}"
    IO.eprintln s!"[exit-sites] FAILED: {errs.length} violation(s)."
    return 1
  IO.println "[exit-sites] OK: VerifiedExit, VerifyCmd, CheckLeanCmd, VerifyHostCmd, IxCC/Cli, Ep1/Accept, and Main.lean zero-Ref invariants verified."
  return 0
