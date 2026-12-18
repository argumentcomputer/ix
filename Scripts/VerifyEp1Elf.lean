import Lean

/-! # EP1 verifier ELF build and Route D verification (`Scripts/VerifyEp1Elf.lean`)

Rebuild both EP1 closures, compile the grounded stdin ELF of a key-pinning EP1
verifier, keep it, and apply the pinned theorem to it with the Route D checker
(`IxCC/tools/VerifyRouteD.lean`).

Prerequisites at the repository root:
  `lake build ix Ix.Cert.MultiStark.OuterCompiledPinnedSound`
  (for a `tiling2-*` profile: `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`)

Trusted binaries are fixed to `.lake/build/bin/ix` and `.lake/build/bin/b3sum`
(the latter is built automatically via `lake build --wfail b3sum` when needed);
setting `IX` or `B3SUM` in the environment is rejected.

Pure Lean 4 replacement for `Scripts/VerifyEp1Elf.sh`.

Usage:
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] [--region BYTES|default] [--stack BYTES] [--out ELF] [--check-digest] [existing-ELF]`
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] --closures-only`
  `lean --run Scripts/VerifyEp1Elf.lean [--profile PROFILE] --derive-pins`
  `lean --run Scripts/VerifyEp1Elf.lean --self-test`

Exit status: `0` on full build/check success (or `--derive-pins`, `--help`, or
`--self-test`), `1` on an unexpected build/runtime error, `2` on a usage error
or disallowed environment override (`IX`/`B3SUM`), `3` when Route D rejects,
`4` when the ELF BLAKE3 digest cannot be verified or fails `--check-digest`,
`5` for `--closures-only` (partial check: closures and pins passed, but no
executable or ABI was verified).
-/

namespace VerifyEp1Elf

open System (FilePath)

private def closuresOnlyExitCode : UInt32 := 5

private def usage : String :=
  "usage: Scripts/VerifyEp1Elf.lean [--profile compact|balanced|tiling2-compact|tiling2-balanced] " ++
  "[--region BYTES|default] [--stack BYTES] [--out ELF] [--check-digest] " ++
  "[existing-ELF|--closures-only|--derive-pins|--self-test]"

private structure ProfileSpec where
  name : String
  target : String
  envRoot : String
  thmDigest : String
  spec : String
  verifier : String
  helpers : String
  theoremSrc : String
  defaultRegion : String
  isTiling2 : Bool

-- Consumer pins for the strict key-pinning EP1 verifier theorem (`OuterCompiledPinnedSound`).
-- Both profiles pin, inside the compiled binary, BLAKE3 of the 1-hop `compiled-trace-v1` outer
-- key bytes whose `shrinker_vk_digest` `tools/formal-aiur.keys` pins (`OuterCompiledPinned`);
-- `lake exe ep1-pinned-keys` ties the two and evaluates the theorem's `outerKeyCheck` hypothesis
-- on those keys. The ELF does NOT bind the inner aggregation verifying key, the Ix statement
-- digest, or `ClaimPolicy` — use `Scripts/Ep1/MakeEp1Frame.lean` (or `MakeEp1Tiling2Frame.lean`
-- for 4-hop) to enforce the pinned inner key and `--expected-claim-digest`, or run `ix verify`.
-- The four Route D pins of each profile are the output of `--derive-pins` for these Lean pins.
private def lookupProfile? : String → Option ProfileSpec
  | "compact" => some {
      name := "compact"
      -- CLI default: `stark compact 1 compiled-trace-v1` (`ULTRA_COMPACT_400KB_ZK`)
      -- Pinned `blake3(vkBytes)` = e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484
      target := "bd20333b2f8278e8e5d2ef2c219d53eeb5b84e373213c4294d65602ec1e5a31d"
      envRoot := "5a9bb2256cbb95c8e4a8ee06b6e573161b0322ac94f721f01d34bf5c0533bd11"
      thmDigest := "af9264882c1a6dd9f9530344f715233390281f31faff6f47545d555948e421d8"
      spec := "90300ffef0c4f06f4ebf2f6f9b04d56cc401f729622c91039b97b9dffe0aaaaa"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned"
      helpers := "Scripts/Ep1/Ep1Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Theorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
    }
  | "balanced" => some {
      name := "balanced"
      -- `stark balanced 1 compiled-trace-v1` (`COMPACT_400KB_BALANCED`)
      -- Pinned `blake3(vkBytes)` = 9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a
      target := "8cbb2e90073ba305f065c59e94791ff6be36a8c14ce0d65ba63278cf771f84d9"
      envRoot := "8e9d6acc5983a1cb4a94c632c6a072044cf5c4f1d57f1be308db3cf6d561320e"
      thmDigest := "be2846a675d522fd088b0062c94c2e8354c4c08ad880914b9ac13fa8a70b6545"
      spec := "25f6c754aa1015fc81410e25903fa41d826aba706e24d8b350a4bd2f1f6ba6a3"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned"
      helpers := "Scripts/Ep1/Ep1Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Theorem.lean"
      defaultRegion := "1073741824"
      isTiling2 := false
    }
  | "tiling2-compact" => some {
      name := "tiling2-compact"
      -- `stark compact-lb5 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-compact-lb5.vk
      -- Pinned `blake3(vkBytes)` = 2245346c41dcf7d72ce86edafa79f85e2990f27075f7362790e23a60505f9b73
      target := "83e6bc0ae599397b81a3128ee378e94e06383295055416d36f6fa1dedbd10e8f"
      envRoot := "6fcc63e6260cb3f684fa75696ab2a698d82448ef198b3dcdada4a5b783ab5264"
      thmDigest := "d75843ec3dd3de1c537a778979b43b59982ae9529e567306ac9e72706248e775"
      spec := "ebca91ba2f379d6b003f668db0adc2815a7c249409eaff76ce08d5ffdae6fb9d"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned"
      helpers := "Scripts/Ep1/Ep1Tiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Tiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
    }
  | "tiling2-balanced" => some {
      name := "tiling2-balanced"
      -- `stark balanced-lb5 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-balanced-lb5.vk
      -- Pinned `blake3(vkBytes)` = 8bf3019fe9db372188ff8fab3ede04ef48e6c29ca535dc3961ef94acb62ebcd9
      target := "bf8f3dd7f081cab95b72b3331e9d55de394bcd660d3bf29f7c948c3ce5041233"
      envRoot := "b309ad7003b0483519d22580b4e750ca8fc8dc90d3f979cebd573d63c9772baa"
      thmDigest := "8f7d9dde68071720949cab9e1de3eb6ddc4b3597677bfaa14d470693d6e6d09e"
      spec := "dd3cc49ba172e9fe073761279e8d6acfade9b4c860e21dad7ed58305d7bbcddd"
      verifier := "Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned"
      helpers := "Scripts/Ep1/Ep1Tiling2Helpers.lean"
      theoremSrc := "Scripts/Ep1/Ep1Tiling2Theorem.lean"
      defaultRegion := "default"
      isTiling2 := true
    }
  | _ => none

private inductive RunMode where
  | build
  | check (elfPath : String)
  | closures
  | derive
  | selfTest
  deriving BEq

private structure Opts where
  profile : String := "compact"
  out? : Option String := none
  checkDigest : Bool := false
  region? : Option String := none
  stack? : Option String := none
  mode : RunMode := .build
  help : Bool := false

private def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--region" :: v :: rest, o => parseOpts rest { o with region? := some v }
  | ["--region"], _ => .error usage
  | "--stack" :: v :: rest, o => parseOpts rest { o with stack? := some v }
  | ["--stack"], _ => .error usage
  | "--profile" :: v :: rest, o => parseOpts rest { o with profile := v }
  | ["--profile"], _ => .error usage
  | "--out" :: v :: rest, o => parseOpts rest { o with out? := some v }
  | ["--out"], _ => .error usage
  | "--check-digest" :: rest, o => parseOpts rest { o with checkDigest := true }
  | "-h" :: _, o | "--help" :: _, o => .ok { o with help := true }
  | arg :: rest, o =>
    if let some v := (arg.dropPrefix? "--region=").map (·.toString) then
      parseOpts rest { o with region? := some v }
    else if let some v := (arg.dropPrefix? "--stack=").map (·.toString) then
      parseOpts rest { o with stack? := some v }
    else if let some v := (arg.dropPrefix? "--profile=").map (·.toString) then
      parseOpts rest { o with profile := v }
    else if let some v := (arg.dropPrefix? "--out=").map (·.toString) then
      parseOpts rest { o with out? := some v }
    else
      if !rest.isEmpty then .error usage
      else if arg == "--closures-only" then .ok { o with mode := .closures }
      else if arg == "--derive-pins" then .ok { o with mode := .derive }
      else if arg == "--self-test" then .ok { o with mode := .selfTest }
      else .ok { o with mode := .check arg }

private def isPositiveDecimal (s : String) : Bool :=
  match s.toList with
  | c :: cs => ('1' ≤ c && c ≤ '9') && cs.all Char.isDigit
  | [] => false

private def runChecked (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd, args, cwd
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    throw <| IO.userError s!"{cmd} {args} failed with exit code {code}"

private def runCapture (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO String := do
  let out ← IO.Process.output { cmd, args, cwd }
  unless out.exitCode == 0 do
    IO.eprint out.stderr
    throw <| IO.userError s!"{cmd} {args} failed with exit code {out.exitCode}"
  return out.stdout

private def runWithLargeStack (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "sh"
    args := #["-c", "ulimit -s 262144 && exec \"$@\"", "_", cmd] ++ args
    cwd
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

private def runWithLargeStackTee (cmd : String) (args : Array String)
    (cwd : Option FilePath := none) : IO (UInt32 × String) := do
  let out ← IO.Process.output {
    cmd := "sh"
    args := #["-c", "ulimit -s 262144 && exec \"$@\"", "_", cmd] ++ args
    cwd
  }
  IO.print out.stdout
  IO.eprint out.stderr
  return (out.exitCode, out.stdout)

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def disallowedEnvVars : List String := ["IX", "B3SUM"]

private def checkDisallowedEnvVars (entries : List (String × Option String)) : Except String Unit :=
  match entries.find? fun (_, val?) => val?.isSome with
  | none => .ok ()
  | some (name, _) =>
    .error s!"environment variable override '{name}' is disallowed; Scripts/VerifyEp1Elf.lean uses only .lake/build/bin/ix and .lake/build/bin/b3sum"

private def rejectDisallowedEnvVars : IO (Except String Unit) := do
  let mut entries : List (String × Option String) := []
  for name in disallowedEnvVars do
    entries := entries ++ [(name, ← IO.getEnv name)]
  return checkDisallowedEnvVars entries

private def parseElfDigestFromRouteOut (text : String) : Except String String :=
  let found := (text.splitOn "\n").filterMap fun line =>
    let trimmed := line.trimAscii.toString
    (trimmed.dropPrefix? "ELF BLAKE3 ").map (·.toString)
  match found with
  | [hex] =>
    if isLowerHex64 hex then .ok hex
    else .error s!"malformed 'ELF BLAKE3' line from VerifyRouteD: {repr hex}"
  | [] => .error "VerifyRouteD output missing 'ELF BLAKE3 <64-hex>' line"
  | _ => .error s!"VerifyRouteD output contained multiple ({found.length}) 'ELF BLAKE3' lines"

private def parseB3SumOutput (expectedPath text : String) : Option String :=
  let trimmed :=
    if text.endsWith "\r\n" then (text.dropEnd 2).toString
    else if text.endsWith "\n" then (text.dropEnd 1).toString
    else text
  match (trimmed.dropSuffix? s!"  {expectedPath}").map (·.toString) with
  | some hex => if isLowerHex64 hex then some hex else none
  | none => none

private def checkElfDigestAgreement (routeDigest? b3Digest? : Except String String) :
    Except String String := do
  let routeDigest ← routeDigest?
  let b3Digest ← b3Digest?
  if routeDigest != b3Digest then
    throw s!"ELF BLAKE3 mismatch: VerifyRouteD reported {routeDigest}, but b3sum computed {b3Digest}"
  return b3Digest

private def ensureB3Sum (root : FilePath) : IO (Except String FilePath) := do
  match ← (runChecked "lake" #["build", "--wfail", "b3sum"] (cwd := some root)).toBaseIO with
  | .error e => return .error s!"failed to build .lake/build/bin/b3sum: {e}"
  | .ok () => pure ()
  let expected := root / ".lake/build/bin/b3sum"
  let b3Path ← match ← (IO.FS.realPath expected).toBaseIO with
    | .ok p => pure p
    | .error e => return .error s!"missing required repository binary {expected}: {e}"
  match ← b3Path.metadata.toBaseIO with
  | .ok md =>
    if md.type != .file then
      return .error s!"required repository binary {b3Path} is not a regular file"
    return .ok b3Path
  | .error e => return .error s!"cannot stat {b3Path}: {e}"

private def computeBlake3 (b3Path filePath : FilePath) : IO (Except String String) := do
  match ← (IO.Process.output { cmd := b3Path.toString, args := #[filePath.toString] }).toBaseIO with
  | .error e => return .error s!"failed to run {b3Path} on {filePath}: {e}"
  | .ok res =>
    if res.exitCode != 0 then
      if !res.stderr.isEmpty then IO.eprint res.stderr
      return .error s!"{b3Path} exited with code {res.exitCode} on {filePath}"
    match parseB3SumOutput filePath.toString res.stdout with
    | some hex => return .ok hex
    | none => return .error s!"unexpected output from {b3Path} on {filePath}: {repr res.stdout}"

private def lookupExpectedDigest (digestsText key : String) : Option String :=
  (digestsText.splitOn "\n").findSome? fun line =>
    let clean := line.trimAscii.toString
    if clean.isEmpty || clean.startsWith "#" then none
    else
      let toks := (clean.splitOn " ").filter (!·.isEmpty)
      match toks with
      | k :: digest :: _ => if k == key then some digest else none
      | _ => none

/-- Normalize an output path without requiring it to exist yet (matching `realpath -m`). -/
private def resolveOutputPath (raw : String) : IO FilePath := do
  let p := FilePath.mk raw
  let parent := p.parent.getD (FilePath.mk ".")
  IO.FS.createDirAll parent
  let realParent ← IO.FS.realPath parent
  let name := p.fileName.getD raw
  return realParent / name

/-- Parse `IxCC/.lake/build/ir/IxCCCorrect/Ep1Bridge/Shipped.setup.json` to collect
`:o.export` build targets and `.c.o.export` linker object paths (no `jq` needed). -/
private def parseSetupJson (setupPath : FilePath) : IO (Array String × Array String) := do
  let text ← IO.FS.readFile setupPath
  let json ← IO.ofExcept (Lean.Json.parse text)
  let importArts ← IO.ofExcept (json.getObjVal? "importArts")
  let .obj map := importArts
    | throw <| IO.userError s!"{setupPath}: expected object for importArts"
  let mut mods : Array String := #[]
  let mut objs : Array String := #[]
  for (modName, val) in map.toArray do
    mods := mods.push s!"+{modName}:o.export"
    match val with
    | .arr outer =>
      match (outer[0]? : Option Lean.Json) with
      | some (.arr inner) =>
        match (inner[0]? : Option Lean.Json) with
        | some (.str oleanPath) =>
          let irPath := oleanPath.replace "/lib/lean/" "/ir/"
          let objPath :=
            if irPath.endsWith ".olean" then
              (irPath.dropEnd 6).toString ++ ".c.o.export"
            else
              irPath
          objs := objs.push objPath
        | _ => throw <| IO.userError s!"{setupPath}: unexpected importArts[{modName}] entry"
      | _ => throw <| IO.userError s!"{setupPath}: empty importArts[{modName}]"
    | _ => throw <| IO.userError s!"{setupPath}: non-array importArts[{modName}]"
  return (mods, objs)

private def runSelfTest : IO Unit := do
  let h1 := "205b40ea76347853077f8a8c192b1dac30b549f09c7214eba149e495f10cc68e"
  let h2 := "1bae6a8fe6d848e7b08ea60e534df7d5ed6645e7769d1c97c9d24eb7deae1e89"
  let ensure (ok : Bool) (msg : String) : IO Unit := do
    unless ok do
      throw <| IO.userError s!"VerifyEp1Elf self-test failed: {msg}"
  ensure (closuresOnlyExitCode != 0) "closuresOnlyExitCode must be non-zero"
  ensure ((checkDisallowedEnvVars [("IX", none), ("B3SUM", none)]).toOption == some ())
    "rejected unset IX and B3SUM"
  ensure ((checkDisallowedEnvVars [("IX", some "/tmp/evil"), ("B3SUM", none)]).toOption.isNone)
    "accepted IX override"
  ensure ((checkDisallowedEnvVars [("IX", some ""), ("B3SUM", none)]).toOption.isNone)
    "accepted empty IX override"
  ensure ((checkDisallowedEnvVars [("IX", none), ("B3SUM", some "/tmp/evil")]).toOption.isNone)
    "accepted B3SUM override"
  ensure ((checkDisallowedEnvVars [("IX", none), ("B3SUM", some "")]).toOption.isNone)
    "accepted empty B3SUM override"
  ensure ((parseElfDigestFromRouteOut s!"ELF BLAKE3 {h1}\nFor every modeled exit 0\n").toOption == some h1)
    "rejected valid VerifyRouteD digest line"
  ensure ((parseElfDigestFromRouteOut "For every modeled exit 0\n").toOption.isNone)
    "accepted missing VerifyRouteD digest line"
  ensure ((parseElfDigestFromRouteOut "ELF BLAKE3 \n").toOption.isNone)
    "accepted empty VerifyRouteD digest"
  ensure ((parseElfDigestFromRouteOut s!"ELF BLAKE3 {h1.toUpper}\n").toOption.isNone)
    "accepted uppercase VerifyRouteD digest"
  ensure ((parseElfDigestFromRouteOut s!"ELF BLAKE3 {h1}\nELF BLAKE3 {h2}\n").toOption.isNone)
    "accepted duplicate VerifyRouteD digest lines"
  ensure (parseB3SumOutput "/tmp/ep1.elf" s!"{h1}  /tmp/ep1.elf\n" == some h1)
    "rejected valid b3sum output"
  ensure (parseB3SumOutput "/tmp/my ep1.elf" s!"{h1}  /tmp/my ep1.elf\n" == some h1)
    "rejected valid b3sum output with space in path"
  ensure (parseB3SumOutput "/tmp/ep1.elf" s!"{h1}  /tmp/other.elf\n" |>.isNone)
    "accepted b3sum output for mismatched path"
  ensure (parseB3SumOutput "/tmp/ep1.elf" s!"{h1} /tmp/ep1.elf\n" |>.isNone)
    "accepted b3sum output with single space separator"
  ensure (parseB3SumOutput "/tmp/ep1.elf" s!"warn\n{h1}  /tmp/ep1.elf\n" |>.isNone)
    "accepted b3sum output with leading line"
  ensure (parseB3SumOutput "/tmp/ep1.elf" s!"{h1.toUpper}  /tmp/ep1.elf\n" |>.isNone)
    "accepted uppercase b3sum output"
  ensure ((checkElfDigestAgreement (.ok h1) (.ok h1)).toOption == some h1)
    "rejected matching Route D and b3sum digests"
  ensure ((checkElfDigestAgreement (.ok h1) (.ok h2)).toOption.isNone)
    "accepted mismatching Route D and b3sum digests"
  ensure ((checkElfDigestAgreement (.error "missing") (.ok h1)).toOption.isNone)
    "accepted missing Route D digest"
  ensure ((checkElfDigestAgreement (.ok h1) (.error "failed")).toOption.isNone)
    "accepted failed b3sum digest"
  ensure ((parseOpts ["--self-test"] {}).toOption.map (·.mode) == some .selfTest)
    "failed to parse --self-test"
  ensure ((parseOpts ["--profile", "balanced", "--closures-only"] {}).toOption.map (·.mode) == some .closures)
    "failed to parse --closures-only"
  ensure ((parseOpts ["--derive-pins"] {}).toOption.map (·.mode) == some .derive)
    "failed to parse --derive-pins"

def run (args : List String) : IO UInt32 := do
  let opts ← match parseOpts args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 2
  if opts.help then
    IO.eprintln usage
    return 0
  if let .error msg ← rejectDisallowedEnvVars then
    IO.eprintln s!"Scripts/VerifyEp1Elf.lean: {msg}"
    return 2
  runSelfTest
  if opts.mode == .selfTest then
    if opts.out?.isSome || opts.checkDigest || opts.region?.isSome || opts.stack?.isSome then
      IO.eprintln "--self-test takes no build or check flags"
      return 2
    IO.println "[verify-ep1-elf] self-test passed."
    return 0
  if opts.mode != .build && opts.out?.isSome then
    IO.eprintln "--out applies only when the script compiles the ELF"
    return 2
  let isBuildOrCheck := match opts.mode with | .build | .check _ => true | _ => false
  if !isBuildOrCheck && opts.checkDigest then
    IO.eprintln "--check-digest needs an ELF"
    return 2
  let some prof := lookupProfile? opts.profile
    | do
      IO.eprintln s!"unknown profile '{opts.profile}' (expected compact, balanced, tiling2-compact or tiling2-balanced)"
      return 2
  let theoremName := s!"{prof.verifier}_sound_bits_124_ep1"
  let regionVal := opts.region?.getD prof.defaultRegion
  let mut layout : Array String := #[]
  let mut digestKey := prof.name
  if !regionVal.isEmpty && regionVal != "default" then
    unless isPositiveDecimal regionVal do
      IO.eprintln s!"--region takes a number of bytes, not '{regionVal}'"
      return 2
    layout := layout ++ #["--region", regionVal]
    digestKey := digestKey ++ s!":region={regionVal}"
  if let some stackVal := opts.stack? then
    if !stackVal.isEmpty then
      unless isPositiveDecimal stackVal do
        IO.eprintln s!"--stack takes a number of bytes, not '{stackVal}'"
        return 2
      layout := layout ++ #["--stack", stackVal]
      digestKey := digestKey ++ s!":stack={stackVal}"
  if opts.mode != .derive && prof.target.isEmpty then
    IO.eprintln s!"profile {prof.name} has no Route D pins yet: run --derive-pins, review the theorem, commit the pins"
    return 2

  let root ← IO.FS.realPath (FilePath.mk ".")
  let elfArg ← match opts.mode with
    | .build =>
      let defaultOut := (root / ".lake/ep1" / s!"ep1-{prof.name}.elf").toString
      let resolved ← resolveOutputPath (opts.out?.getD defaultOut)
      pure resolved.toString
    | .check existing =>
      let resolved ← IO.FS.realPath (FilePath.mk existing)
      pure resolved.toString
    | .closures => pure "--closures-only"
    | .derive | .selfTest => pure ""

  let work ← IO.FS.createTempDir
  try
    let ixExpected := root / ".lake/build/bin/ix"
    let ixPath ← match ← (IO.FS.realPath ixExpected).toBaseIO with
      | .ok p => pure p
      | .error e =>
        IO.eprintln s!"Scripts/VerifyEp1Elf.lean: missing required repository binary {ixExpected} (run `lake build ix` first): {e}"
        return 2
    match ← ixPath.metadata.toBaseIO with
    | .ok md =>
      if md.type != .file then
        IO.eprintln s!"Scripts/VerifyEp1Elf.lean: required repository binary {ixPath} is not a regular file"
        return 2
    | .error e =>
      IO.eprintln s!"Scripts/VerifyEp1Elf.lean: cannot stat {ixPath}: {e}"
      return 2
    let helperStem := (FilePath.mk prof.helpers).fileStem.getD "Ep1Helpers"
    let helperOlean := work / s!"{helperStem}.olean"
    runChecked "lake" #["env", "lean", "-R", "Scripts/Ep1", "-o", helperOlean.toString, prof.helpers]
    let binIxe := work / "bin.ixe"
    let binReport := work / "bin.report.json"
    runChecked "lake" #[
      "env", ixPath.toString, "compile", "--no-build",
      "--consts", prof.verifier, "--equations",
      "--report", binReport.toString,
      "--out", binIxe.toString, prof.helpers
    ]
    let thmConsts := s!"{prof.verifier},{theoremName},ep1GetDNil,ep1GetDZero"
    let baseLeanPath := (← runCapture "lake" #["env", "printenv", "LEAN_PATH"]).trimAscii.toString
    let mergedLeanPath :=
      if baseLeanPath.isEmpty then work.toString else s!"{work}:{baseLeanPath}"
    let thmIxe := work / "thm.ixe"
    runChecked "lake" #[
      "env", "env", s!"LEAN_PATH={mergedLeanPath}",
      ixPath.toString, "compile", "--no-build",
      "--consts", thmConsts, "--equations", "--anon",
      "--out", thmIxe.toString, prof.theoremSrc
    ]

    if opts.mode == .derive then
      let thmNamedIxe := work / "thm-named.ixe"
      runChecked "lake" #[
        "env", "env", s!"LEAN_PATH={mergedLeanPath}",
        ixPath.toString, "compile", "--no-build",
        "--consts", thmConsts, "--equations",
        "--out", thmNamedIxe.toString, prof.theoremSrc
      ]
      let b3Path ← match ← ensureB3Sum root with
        | .ok p => pure p
        | .error msg =>
          IO.eprintln s!"Scripts/VerifyEp1Elf.lean: {msg}"
          return 4
      let dTarget := (← runCapture "lake" #[
        "env", ixPath.toString, "env", "addr", prof.verifier, "--ixe", binIxe.toString
      ]).trimAscii.toString
      let reportJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile binReport))
      let dEnvRoot ← IO.ofExcept (reportJson.getObjValAs? String "root")
      let dThmDigest ← match ← computeBlake3 b3Path thmIxe with
        | .ok d => pure d
        | .error msg =>
          IO.eprintln s!"Scripts/VerifyEp1Elf.lean: failed to compute theorem closure BLAKE3: {msg}"
          return 4
      let dSpec := (← runCapture "lake" #[
        "env", ixPath.toString, "env", "addr", theoremName, "--ixe", thmNamedIxe.toString
      ]).trimAscii.toString
      IO.println s!"Route D pins of the current sources ({prof.name}):"
      IO.println s!"    target={dTarget}"
      IO.println s!"    env_root={dEnvRoot}"
      IO.println s!"    thm_digest={dThmDigest}"
      IO.println s!"    spec={dSpec}"
      IO.println "Review the theorem at spec, commit these four values above, then run without --derive-pins."
      return 0

    let ixccDir := root / "IxCC"
    let modName := "IxCCCorrect.Ep1Bridge.Shipped"
    let irBase := ".lake/build/ir/IxCCCorrect/Ep1Bridge/Shipped"
    runChecked "lake" #["build", "ixcc", "IxCCCorrect"] (cwd := some ixccDir)
    let (mods, objs) ← parseSetupJson (ixccDir / s!"{irBase}.setup.json")
    runChecked "lake" (#["build", s!"+{modName}:o.export"] ++ mods) (cwd := some ixccDir)
    let objectsRsp := work / "objects.rsp"
    let rspLines := (objs.push s!"{irBase}.c.o.export").map fun p => (Lean.Json.str p).compress
    IO.FS.writeFile objectsRsp ("\n".intercalate rspLines.toList ++ "\n")
    let routeC := work / "route.c"
    let routeBin := work / "route"
    runChecked "lake" #["env", "lean", "-c", routeC.toString, "tools/VerifyRouteD.lean"]
      (cwd := some ixccDir)
    runChecked "lake" #["env", "leanc", "-O2", "-o", routeBin.toString, routeC.toString, s!"@{objectsRsp}"]
      (cwd := some ixccDir)

    if opts.mode == .build then
      let compileArgs :=
        #["compile", binIxe.toString,
          "--root", prof.verifier,
          "-o", (work / "ep1.o").toString,
          "--exe", elfArg, "--stdin", "--rc", "on", "--opt", "--embed-cert"
        ] ++ layout
      let rc ← runWithLargeStack ".lake/build/bin/ixcc" compileArgs (cwd := some ixccDir)
      unless rc == 0 do
        throw <| IO.userError s!"ixcc compile failed with exit code {rc}"

    let (routeRc, routeOut) ← runWithLargeStackTee routeBin.toString #[
      elfArg, binIxe.toString, thmIxe.toString,
      prof.target, prof.envRoot, prof.thmDigest, prof.spec
    ] (cwd := some ixccDir)
    unless routeRc == 0 do
      return 3
    if opts.mode == .closures then
      IO.eprintln s!"Scripts/VerifyEp1Elf.lean: --closures-only is a partial check (no executable or ABI was verified); exiting {closuresOnlyExitCode}."
      return closuresOnlyExitCode

    let b3Path ← match ← ensureB3Sum root with
      | .ok p => pure p
      | .error msg =>
        IO.eprintln s!"Scripts/VerifyEp1Elf.lean: {msg}"
        return 4
    let b3Digest? ← computeBlake3 b3Path (FilePath.mk elfArg)
    let routeDigest? := parseElfDigestFromRouteOut routeOut
    let digest ← match checkElfDigestAgreement routeDigest? b3Digest? with
      | .ok d => pure d
      | .error msg =>
        IO.eprintln s!"Scripts/VerifyEp1Elf.lean: failed to verify ELF BLAKE3 for {elfArg}: {msg}"
        return 4
    let elfSize := (← (FilePath.mk elfArg).metadata).byteSize
    let shortProfile := ((prof.name.dropPrefix? "tiling2-").map (·.toString)).getD prof.name
    IO.println s!"ELF {elfArg}: {elfSize} bytes, BLAKE3 {digest}"
    IO.println s!"Applied {theoremName} to the stdin bytes in every model of the pinned theorem environment."
    IO.println s!"A modeled exit 0 printing #1 implies strict {shortProfile} acceptance under the pinned outer key."
    if prof.isTiling2 then
      IO.println "The 124-bit ROM conclusion is about the terminal outer circuit only, and also needs the key checks:"
      IO.println "OuterCompact.outerKeyChecksPinnedVk runs in ix verify; the fixed-root hypothesis is evaluated by no run."
    else
      IO.println "The 124-bit ROM conclusion also needs outerKeyCheck of that key, which lake exe ep1-pinned-keys evaluates."
    IO.println "The ELF binds only the outer verifying key; bind the inner aggregation key digest, expected claim digest, and ClaimPolicy independently (e.g. via Scripts/Ep1/MakeEp1Frame.lean / MakeEp1Tiling2Frame.lean or ix verify)."
    if opts.checkDigest then
      let digestsText ← IO.FS.readFile (root / "Scripts/Ep1/elf-digests.txt")
      match lookupExpectedDigest digestsText digestKey with
      | none =>
        IO.eprintln s!"ELF BLAKE3 {digest} differs from Scripts/Ep1/elf-digests.txt ({digestKey}: no line)"
        return 4
      | some want =>
        if !isLowerHex64 want || digest != want then
          IO.eprintln s!"ELF BLAKE3 {digest} differs from Scripts/Ep1/elf-digests.txt ({digestKey}: {want})"
          return 4
        IO.println "ELF BLAKE3 matches Scripts/Ep1/elf-digests.txt."
    return 0
  finally
    try IO.FS.removeDirAll work catch _ => pure ()

end VerifyEp1Elf

def main (args : List String) : IO UInt32 :=
  VerifyEp1Elf.run args
