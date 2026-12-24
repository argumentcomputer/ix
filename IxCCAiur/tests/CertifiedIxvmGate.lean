import Lean

/-! # Certified compiled-IxVM integration & fail-closed policy gate (`IxCCAiur/tests/CertifiedIxvmGate.lean`)

Run from the repository root after building `ixcc-aiur`:
  `lean --run IxCCAiur/tests/CertifiedIxvmGate.lean`

Pure Lean 4 replacement for `IxCCAiur/tests/certified-ixvm-gate.sh`
(uses sidecar-free `AutoHints` auto-ingress).
-/

namespace CertifiedIxvmGate

open System (FilePath)

private def hasSubstr (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def fileNonEmpty (p : FilePath) : IO Bool := do
  if !(← p.pathExists) then return false
  return (← p.metadata).byteSize > 0

private def runDriver (driver : String) (args : Array String) : IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd := driver, args }
  return (out.exitCode, out.stdout ++ out.stderr)

private def runChecked (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, stdout := .inherit, stderr := .inherit }
  let code ← child.wait
  unless code == 0 do
    throw <| IO.userError s!"{cmd} {args} failed with exit code {code}"

def run : IO UInt32 := do
  let driver := (← IO.getEnv "IXCC_AIUR").getD "IxCCAiur/.lake/build/bin/ixcc-aiur"
  let fixtures := FilePath.mk "IxCCAiur/tests/general-certified-gate"
  let gateDir := FilePath.mk "IxCCAiur/tests/certified-ixvm-gate"
  let rootDir ← IO.FS.realPath (FilePath.mk ".")
  let output ← IO.FS.createTempDir
  try
    -- 1. Lean fail-closed policy guards on CertifiedCutoverReport.
    runChecked "lake" #["-d", "IxCCAiur", "env", "lean", (rootDir / gateDir / "PolicyCheck.lean").toString]
    IO.println "CertifiedCutoverReport fail-closed guards passed"

    let natIxe := (fixtures / "natCase.ixe").toString

    -- 2a. Certified `--preset ixvm` policy acceptance for `--const-fold` and `--inline-fuse`.
    -- On the non-IxVM `natCase` fixture, these must NOT fail `certifiedPolicyError?` (they
    -- proceed past certified policy validation to `--params-entry` compilation).
    let acceptCases : List (String × Array String) := [
      ("preset-ixvm-default", #[]),
      ("const-fold", #["--const-fold"]),
      ("inline-fuse", #["--inline-fuse"]),
      ("const-fold-inline-fuse", #["--const-fold", "--inline-fuse", "--row-cap", "137438953472"])
    ]
    for (label, extra) in acceptCases do
      let outPkg := output / s!"{label}.ixa"
      let args := #[natIxe, "--root", "natCase", "--certified-build", "--preset", "ixvm"] ++
        extra ++ #["-o", outPkg.toString]
      let (rc, log) ← runDriver driver args
      if hasSubstr log "certified build forbids --const-fold" ||
         hasSubstr log "certified build forbids --inline-fuse" then
        IO.eprint log
        IO.eprintln s!"Unexpected certified policy refusal for {label} (exit {rc})"
        return 1
      IO.println s!"policy accepted ({rc}): {label}"

    -- 2b. Fail-closed `ixcc-aiur --certified-build --preset ixvm` policy refusals.
    let refuseCases : List (String × Array String) := [
      ("fuel-erase-100", #["--fuel-erase-min", "100"]),
      ("goldilocks-limb-add", #["--goldilocks-limb-add"]),
      ("field-lower-limb-add", #["--field-lower", "--goldilocks-limb-add"]),
      ("params-stream-entry", #["--params-stream-entry"]),
      ("partial-eval", #["--partial-eval"]),
      ("auto-vectorize", #["--auto-vectorize"]),
      ("enable-guesses", #["--enable-guesses"]),
      ("max-degree", #["--max-degree", "5"])
    ]
    for (label, extra) in refuseCases do
      let outPkg := output / s!"{label}.ixa"
      let outPin := FilePath.mk s!"{outPkg}.pin.json"
      let args := #[natIxe, "--root", "natCase", "--certified-build", "--preset", "ixvm"] ++
        extra ++ #["-o", outPkg.toString]
      let (rc, log) ← runDriver driver args
      if rc == 0 || (← outPkg.pathExists) || (← outPin.pathExists) then
        IO.eprint log
        IO.eprintln s!"Expected fail-closed refusal for {label} (exit {rc})"
        return 1
      IO.println s!"refused ({rc}): {label}"

    -- Also verify `--certified-build --no-params-entry --params-stream-entry` is refused.
    let streamPkg := output / "stream-no-params.ixa"
    let streamPin := FilePath.mk s!"{streamPkg}.pin.json"
    let (streamRc, streamLog) ← runDriver driver #[
        natIxe,
        "--root", "natCase", "--certified-build", "--no-params-entry",
        "--params-stream-entry", "-o", streamPkg.toString
      ]
    if streamRc == 0 || (← streamPkg.pathExists) || (← streamPin.pathExists) then
      IO.eprint streamLog
      IO.eprintln s!"Expected fail-closed refusal for --no-params-entry --params-stream-entry (exit {streamRc})"
      return 1
    IO.println s!"refused ({streamRc}): no-params-entry + params-stream-entry"

    -- 3. Positive certified pin emission check (fast fixture).
    let posPkg := output / "natCase.ixa"
    let posPin := FilePath.mk s!"{posPkg}.pin.json"
    let (posRc, posLog) ← runDriver driver #[
        natIxe,
        "--root", "natCase", "--args", "5", "--certified-build",
        "--no-params-entry", "-o", posPkg.toString
      ]
    let pinOk ← do
      if posRc != 0 || !(← fileNonEmpty posPkg) || !(← fileNonEmpty posPin) then
        pure false
      else
        match Lean.Json.parse (← IO.FS.readFile posPin) with
        | .error _ => pure false
        | .ok j =>
          pure (
            (j.getObjValAs? Bool "certified_build").toOption == some true &&
            (j.getObjValAs? Bool "certified_artifact").toOption == some true &&
            (j.getObjValAs? Bool "const_fold").toOption == some false &&
            (j.getObjValAs? Bool "inline_fuse").toOption == some false &&
            (j.getObjValAs? Nat "entry_index").toOption == some 0 &&
            (j.getObjValAs? Nat "fuel_erase_min").toOption == some 36028797018963968 &&
            (j.getObjValAs? Nat "row_cap").toOption == some 549755813888 &&
            (j.getObjValAs? Bool "static_hfuel_ok").toOption == some true
          )
    unless pinOk do
      IO.eprint posLog
      if ← posPin.pathExists then IO.eprintln (← IO.FS.readFile posPin)
      IO.eprintln "Expected certified pin metadata on natCase.ixa.pin.json"
      return 1
    IO.println "certified pin metadata emission passed"

    -- 4. Rust `crates/ixvm` certified pin & `--params-entry` ABI positive + negative-tamper suite.
    runChecked "cargo" #["test", "--locked", "-p", "ixvm", "--features", "stark"]
    IO.println "crates/ixvm certified pin & ABI suite passed"
    return 0
  finally
    try IO.FS.removeDirAll output catch _ => pure ()

end CertifiedIxvmGate

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => CertifiedIxvmGate.run
  | _ =>
    IO.eprintln "usage: CertifiedIxvmGate.lean"
    return 2
