import Lean
import IxCCAiur.Driver
import IxCCAiur.IxonSchedule
import IxCCAiur.CertifiedBindings23

/-! # General certified-build gate test (`IxCCAiur/tests/GeneralCertifiedGate.lean`)

Run from the repository root after building `ixcc-aiur`:
  `lake -d IxCCAiur env lean --run IxCCAiur/tests/GeneralCertifiedGate.lean`

Pure Lean 4 replacement for `IxCCAiur/tests/general-certified-gate.sh`
(eliminating inline Python and temporary `CheckDigest.lean` generation).
Automatically omits `--equations` when the `.equations.json` sidecar is absent
so both explicit-equations and auto-ingress closures work seamlessly.
-/

namespace GeneralCertifiedGate

open System (FilePath)
open IxCC.AiurBackend

private def hasSubstr (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def eqArgsFor (fixtures : FilePath) (root : String) : IO (Array String) := do
  let eqPath := fixtures / s!"{root}.equations.json"
  if ← eqPath.pathExists then
    return #["--equations", eqPath.toString]
  else
    return #[]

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

private def parsePinJson? (pinPath : FilePath) : IO (Option Lean.Json) := do
  if !(← fileNonEmpty pinPath) then return none
  return (Lean.Json.parse (← IO.FS.readFile pinPath)).toOption

/-- Match `ixcc-aiur: (grounded front check failed|ground-check failed closed|canonical shape check failed|--certified-build (general) failed closed on:).*no package written` on any single line. -/
private def hasWordRefusalLine (log : String) : Bool :=
  let prefixes := [
    "ixcc-aiur: grounded front check failed",
    "ixcc-aiur: ground-check failed closed",
    "ixcc-aiur: canonical shape check failed",
    "ixcc-aiur: --certified-build (general) failed closed on:"
  ]
  (log.splitOn "\n").any fun line =>
    prefixes.any fun pfx =>
      match line.splitOn pfx with
      | _ :: after :: rest => hasSubstr (pfx.intercalate (after :: rest)) "no package written"
      | _ => false

/-- Generate the unauthenticated §7 `CircuitMeta` fixture and negative allowlists directly in Lean
(matching `IxCCAiur/tests/general-certified-gate/MakeSec7Fixture.lean`). -/
private def writeSec7Fixtures (srcIxe outIxe wrongAllowlist non23Allowlist : FilePath) : IO Unit := do
  let baseBytes ← IO.FS.readBinFile srcIxe
  let fakeAddr : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-unauth-sec7-target".toUTF8
  let otherAddr : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-wrong-allowlist-addr".toUTF8
  let sched : Schedule.CircuitSchedule := {
    byAddress := [(fakeAddr, { intrinsic := some "blake3.hash" })]
  }
  let sec7 ← IO.ofExcept (IxonSchedule.encodeSection sched [])
  IO.FS.writeBinFile outIxe (baseBytes ++ sec7)
  let wrongJson := CertifiedBindings23.CertifiedBindingAllowlist.toJson
    [{ addr := otherAddr, kind := .blake3Hash }]
  IO.FS.writeFile wrongAllowlist (wrongJson.pretty ++ "\n")
  let non23Json := Lean.Json.mkObj [
    ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
    ("bindings", Lean.Json.arr #[Lean.Json.mkObj [
      ("address", .str fakeAddr.toHex),
      ("intrinsic", .str "ixvm.io.read_claim")
    ]])
  ]
  IO.FS.writeFile non23Allowlist (non23Json.pretty ++ "\n")

def run : IO UInt32 := do
  let driver := (← IO.getEnv "IXCC_AIUR").getD "IxCCAiur/.lake/build/bin/ixcc-aiur"
  let fixtures := FilePath.mk "IxCCAiur/tests/general-certified-gate"
  let rootDir ← IO.FS.realPath (FilePath.mk ".")
  let output ← IO.FS.createTempDir
  try
    -- 1. Unit check GeneralCertifiedReport fail-closed refusal guards.
    runChecked "lake" #["-d", "IxCCAiur", "env", "lean", (rootDir / fixtures / "Report.lean").toString]

    let compileDefault (rootName : String) (outPath : FilePath) : IO (UInt32 × String) := do
      let eqArgs ← eqArgsFor fixtures rootName
      runDriver driver (
        #[(fixtures / s!"{rootName}.ixe").toString] ++ eqArgs ++ #[
          "--root", rootName, "--args", "5", "-o", outPath.toString
        ])

    let compileExplicitCertified (rootName : String) (outPath : FilePath) : IO (UInt32 × String) := do
      let eqArgs ← eqArgsFor fixtures rootName
      runDriver driver (
        #[(fixtures / s!"{rootName}.ixe").toString] ++ eqArgs ++ #[
          "--root", rootName, "--args", "5", "--certified-build",
          "--no-params-entry", "-o", outPath.toString
        ])

    -- 2. Certified-by-default test (B-3 + B-5): bare flags must produce a certified package with groundCheck ok.
    let defPkg := output / "natCase.default.ixa"
    let defPin := FilePath.mk s!"{defPkg}.pin.json"
    let (defRc, defLog) ← compileDefault "natCase" defPkg
    let defJson? ← parsePinJson? defPin
    let defOk :=
      defRc == 0 &&
      (← fileNonEmpty defPkg) &&
      hasSubstr defLog "[CERTIFIED]" &&
      hasSubstr defLog "ground-check: ok" &&
      hasSubstr defLog "general-certified-checks: mandatoryOk=true" &&
      match defJson? with
      | some j =>
        j.getObjValAs? Bool "certified_build" == .ok true &&
        j.getObjValAs? Bool "certified_artifact" == .ok true &&
        j.getObjValAs? Bool "ground_check_ok" == .ok true &&
        j.getObjValAs? Nat "entry_index" == .ok 0
      | none => false
    unless defOk do
      IO.eprint defLog
      if ← defPin.pathExists then IO.eprintln (← IO.FS.readFile defPin)
      IO.eprintln "Expected default certified package for natCase"
      return 1
    let some defJson := defJson? | return 1
    unless defJson.getObjValAs? Nat "row_cap" == .ok 549755813888 &&
           defJson.getObjValAs? Bool "static_hfuel_ok" == .ok true do
      IO.eprintln (← IO.FS.readFile defPin)
      IO.eprintln "Expected S8-04 row_cap and static_hfuel_ok in natCase.default.ixa.pin.json"
      return 1
    IO.println "natCase produced a certified package under default flags with S8-04 row_cap pin"

    -- 3. Explicit `--certified-build --no-params-entry` parity, `--grounded-front`,
    --    pin digest check & 1-byte tamper detection (B-8).
    let expPkg := output / "natCase.explicit.ixa"
    let expPin := FilePath.mk s!"{expPkg}.pin.json"
    let (expRc, expLog) ← compileExplicitCertified "natCase" expPkg
    let defBytes ← IO.FS.readBinFile defPkg
    let expBytes ← if expRc == 0 && (← expPkg.pathExists) then IO.FS.readBinFile expPkg else pure ByteArray.empty
    unless expRc == 0 && defBytes == expBytes do
      IO.eprint expLog
      IO.eprintln "Expected bit-for-bit identical package between default and explicit certified flags"
      return 1

    let natEq ← eqArgsFor fixtures "natCase"
    let natIxe := (fixtures / "natCase.ixe").toString
    let gndPkg := output / "natCase.grounded.ixa"
    let gndPin := FilePath.mk s!"{gndPkg}.pin.json"
    let (gndRc, gndLog) ← runDriver driver (
      #[natIxe] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--grounded-front", "-o", gndPkg.toString
      ])
    let gndJson? ← parsePinJson? gndPin
    let gndOk :=
      gndRc == 0 &&
      (← fileNonEmpty gndPkg) &&
      hasSubstr gndLog "ground-check: ok" &&
      match gndJson? with
      | some j => j.getObjValAs? Bool "ground_check_ok" == .ok true
      | none => false
    unless gndOk do
      IO.eprint gndLog
      IO.eprintln "Expected --grounded-front certified package for natCase"
      return 1
    IO.println "natCase succeeded under explicit --grounded-front"

    let pinDigest := (defJson.getObjValAs? String "package_blake3").toOption.getD ""
    let expJson? ← parsePinJson? expPin
    let explicitDigest := (expJson?.bind fun j => (j.getObjValAs? String "package_blake3").toOption).getD ""
    if pinDigest.isEmpty || pinDigest != explicitDigest then
      IO.eprintln s!"Pin package_blake3 mismatch: default={pinDigest} explicit={explicitDigest}"
      return 1

    -- Verify pin digest matches actual package bytes and 1-byte tamper triggers digest-drift detection.
    if defBytes.size == 0 then
      IO.eprintln "Unexpected empty natCase.default.ixa"
      return 1
    let lastIdx := defBytes.size - 1
    let tamperedBytes := defBytes.set! lastIdx (defBytes[lastIdx]! ^^^ 0x01)
    let dOrig := Driver.blake3Hex defBytes
    let dTamp := Driver.blake3Hex tamperedBytes
    if dOrig != pinDigest then
      IO.eprintln s!"package_blake3 mismatch: actual={dOrig} pin={pinDigest}"
      return 1
    if dTamp == pinDigest then
      IO.eprintln "digest-drift check failed: tampered package matched pinned digest"
      return 1
    IO.println s!"natCase package_blake3 verified ({pinDigest}) and 1-byte tamper detected"

    -- 4. Fail-closed refusal of uncertified passes without --uncertified.
    for badFlag in ["--inline-fuse", "--const-fold", "--skip-shape-check"] do
      let badPkg := output / s!"natCase.bad.{badFlag}.ixa"
      let (rc, log) ← runDriver driver (
        #[natIxe] ++ natEq ++ #["--root", "natCase", "--args", "5", badFlag, "-o", badPkg.toString])
      if rc != 1 || (← badPkg.pathExists) then
        IO.eprint log
        IO.eprintln s!"Expected certified refusal for natCase with {badFlag} (exit {rc})"
        return 1
      IO.println s!"natCase with {badFlag} refused"

    -- 5. Fail-closed refusal on all four word fixtures under default certified mode.
    for rootName in ["wordCase64", "wordCase32", "wordId64", "wordCase64b"] do
      let wordPkg := output / s!"{rootName}.ixa"
      let (rc, log) ← compileDefault rootName wordPkg
      if rc != 1 || (← wordPkg.pathExists) || !hasWordRefusalLine log then
        IO.eprint log
        IO.eprintln s!"Expected a default certified-build refusal for {rootName} (exit {rc})"
        return 1
      IO.println s!"{rootName} refused under default certified mode"

    -- 6. Explicit `--typed --uncertified` opt-out succeeds and stamps `certified_build=false` (B-3).
    let w64Eq ← eqArgsFor fixtures "wordCase64"
    let uncertPkg := output / "wordCase64.uncert.ixa"
    let uncertPin := FilePath.mk s!"{uncertPkg}.pin.json"
    let (uncertRc, uncertLog) ← runDriver driver (
      #[(fixtures / "wordCase64.ixe").toString] ++ w64Eq ++ #[
        "--root", "wordCase64", "--args", "5", "--typed", "--uncertified",
        "-o", uncertPkg.toString
      ])
    let uncertJson? ← parsePinJson? uncertPin
    let uncertOk :=
      uncertRc == 0 &&
      (← fileNonEmpty uncertPkg) &&
      hasSubstr uncertLog "[UNCERTIFIED]" &&
      match uncertJson? with
      | some j => j.getObjValAs? Bool "certified_build" == .ok false
      | none => false
    unless uncertOk do
      IO.eprint uncertLog
      IO.eprintln "Expected explicit --typed --uncertified opt-out to succeed for wordCase64"
      return 1
    IO.println "wordCase64 succeeded under explicit --typed --uncertified opt-out"

    -- 7. S8-02 negative/positive controls: external `--schedule` contract & unauthenticated §7 CircuitMeta.
    let evilSchedAddr := output / "evil-sched-addr.json"
    IO.FS.writeFile evilSchedAddr (
      "{\n" ++
      "  \"format\": \"ixcc/circuit-schedule/1\",\n" ++
      "  \"byAddress\": {\n" ++
      "    \"0000000000000000000000000000000000000000000000000000000000000001\": {\n" ++
      "      \"intrinsic\": \"blake3.hash\"\n" ++
      "    }\n" ++
      "  }\n" ++
      "}\n")
    let evilSchedCfg := output / "evil-sched-cfg.json"
    IO.FS.writeFile evilSchedCfg (
      "{\n" ++
      "  \"format\": \"ixcc/circuit-schedule/1\",\n" ++
      "  \"aiurConfig\": {\n" ++
      "    \"maxDegree\": 5\n" ++
      "  }\n" ++
      "}\n")
    let goodSchedGroup := output / "good-sched-group.json"
    IO.FS.writeFile goodSchedGroup (
      "{\n" ++
      "  \"format\": \"ixcc/circuit-schedule/1\",\n" ++
      "  \"groups\": {\n" ++
      "    \"g0\": []\n" ++
      "  },\n" ++
      "  \"budget\": {\n" ++
      "    \"maxChips\": 64\n" ++
      "  }\n" ++
      "}\n")

    for (tag, schedFile) in [("evil-sched-addr", evilSchedAddr), ("evil-sched-cfg", evilSchedCfg)] do
      let pkg := output / s!"{tag}.ixa"
      let (rc, log) ← runDriver driver (
        #[natIxe] ++ natEq ++ #[
          "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
          "--schedule", schedFile.toString, "-o", pkg.toString
        ])
      if rc != 1 || (← pkg.pathExists) || !hasSubstr log "rejects arbitrary --schedule" then
        IO.eprint log
        IO.eprintln s!"Expected --certified-build refusal for arbitrary --schedule ({tag}, exit {rc})"
        return 1
      IO.println s!"S8-02 arbitrary --schedule refused ({tag})"

    let goodPkg := output / "good-sched-group.ixa"
    let (goodRc, goodLog) ← runDriver driver (
      #[natIxe] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
        "--schedule", goodSchedGroup.toString, "-o", goodPkg.toString
      ])
    if goodRc != 0 || !(← fileNonEmpty goodPkg) || !hasSubstr goodLog "[CERTIFIED]" then
      IO.eprint goodLog
      IO.eprintln "Expected certified grouping/budget --schedule to pass"
      return 1
    IO.println "S8-02 certified grouping/budget --schedule accepted"

    let sec7Ixe := output / "natCase-sec7-unauth.ixe"
    let wrongAl := output / "wrong-allowlist.json"
    let non23Al := output / "non23-allowlist.json"
    writeSec7Fixtures (fixtures / "natCase.ixe") sec7Ixe wrongAl non23Al

    let sec7UnauthPkg := output / "sec7-unauth.ixa"
    let (uRc, uLog) ← runDriver driver (
      #[sec7Ixe.toString] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
        "-o", sec7UnauthPkg.toString
      ])
    if uRc != 1 || (← sec7UnauthPkg.pathExists) ||
       !hasSubstr uLog "rejected unauthenticated §7/schedule intrinsic binding" then
      IO.eprint uLog
      IO.eprintln s!"Expected --certified-build refusal for unauthenticated §7 binding (exit {uRc})"
      return 1
    IO.println "S8-02 unauthenticated §7 CircuitMeta binding refused (empty allowlist)"

    let wrongAlPkg := output / "sec7-wrong-al.ixa"
    let (wRc, wLog) ← runDriver driver (
      #[sec7Ixe.toString] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
        "--certified-bindings-allowlist", wrongAl.toString,
        "-o", wrongAlPkg.toString
      ])
    if wRc != 1 || (← wrongAlPkg.pathExists) ||
       !hasSubstr wLog "rejected unauthenticated §7/schedule intrinsic binding" then
      IO.eprint wLog
      IO.eprintln s!"Expected --certified-build refusal for wrong-address allowlist (exit {wRc})"
      return 1
    IO.println "S8-02 mismatched-address allowlist refused"

    let non23AlPkg := output / "sec7-non23-al.ixa"
    let (nRc, nLog) ← runDriver driver (
      #[sec7Ixe.toString] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
        "--certified-bindings-allowlist", non23Al.toString,
        "-o", non23AlPkg.toString
      ])
    if nRc != 1 || (← non23AlPkg.pathExists) ||
       !hasSubstr nLog "not one of the 23 certified bindings" then
      IO.eprint nLog
      IO.eprintln s!"Expected --certified-build refusal for non-23 allowlist entry (exit {nRc})"
      return 1
    IO.println "S8-02 non-23 allowlist entry refused"

    -- 8. S8-04 negative/positive controls: --row-cap range & staticHfuelParametric pinning.
    for badCap in ["0", "549755813889"] do
      let capPkg := output / s!"bad-rowcap-{badCap}.ixa"
      let (rc, log) ← runDriver driver (
        #[natIxe] ++ natEq ++ #[
          "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
          "--row-cap", badCap, "-o", capPkg.toString
        ])
      if rc != 1 || (← capPkg.pathExists) || !hasSubstr log "requires 1 <= --row-cap <=" then
        IO.eprint log
        IO.eprintln s!"Expected --certified-build refusal for --row-cap {badCap} (exit {rc})"
        return 1
      IO.println s!"S8-04 invalid --row-cap {badCap} refused"

    let cap20Pkg := output / "natCase-cap20.ixa"
    let cap20Pin := FilePath.mk s!"{cap20Pkg}.pin.json"
    let (cap20Rc, cap20Log) ← runDriver driver (
      #[natIxe] ++ natEq ++ #[
        "--root", "natCase", "--args", "5", "--certified-build", "--no-params-entry",
        "--row-cap", "1048576", "-o", cap20Pkg.toString
      ])
    let cap20Json? ← parsePinJson? cap20Pin
    let cap20Ok :=
      cap20Rc == 0 &&
      match cap20Json? with
      | some j =>
        j.getObjValAs? Nat "row_cap" == .ok 1048576 &&
        j.getObjValAs? Bool "static_hfuel_ok" == .ok true
      | none => false
    unless cap20Ok do
      IO.eprint cap20Log
      IO.eprintln "Expected --row-cap 1048576 to be pinned in natCase-cap20.ixa.pin.json"
      return 1
    IO.println "S8-04 custom --row-cap 1048576 pinned cleanly"
    return 0
  finally
    try IO.FS.removeDirAll output catch _ => pure ()

end GeneralCertifiedGate

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => GeneralCertifiedGate.run
  | _ =>
    IO.eprintln "usage: GeneralCertifiedGate.lean"
    return 2
