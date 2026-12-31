import Lean
import Ix.Ixon

/-! # Lean vs IxCK differential check (`Scripts/CheckIxckDifferential.lean`)

Run from the repository root with:
  `lake env lean --run Scripts/CheckIxckDifferential.lean`

Pure Lean 4 replacement for `Scripts/CheckIxckDifferential.py`.
-/

namespace CheckIxckDifferential

open System (FilePath)

private def binDir : FilePath := ".lake/build/bin"

structure DiffCase where
  name : String
  body : String
  expected : UInt32
  status : String
  marker : String

-- Each source is accepted by Lean. The expected IxCK status and distinguishing
-- diagnostic are part of the corpus. A change in either direction requires review.
private def cases : List DiffCase := [
  { name := "Conversion"
    body := "\ntheorem sharedProof (p : Prop) (h k : p) : h = k := rfl\n" ++
            "theorem unitLike (x y : Unit) : x = y := rfl\n" ++
            "theorem headProof (p q : Prop) (x y : And p q) : x = y := rfl\n" ++
            "theorem addNat : Nat.add 3 4 = 7 := rfl\n"
    expected := 0
    status := "ok"
    marker := "host admission statement" },
  { name := "UserAxiom"
    body := "axiom extraNatural : Nat"
    expected := 8
    status := "unsupported"
    marker := "HostCompatibility.extraNatural: decline non-standard axiom" },
  { name := "UnsafeData"
    body := "unsafe inductive NativeToken where\n  | make"
    expected := 8
    status := "unsupported"
    marker := "HostCompatibility.NativeToken: decline reader: unsafe inductive" },
  { name := "Tier"
    body := "unsafe axiom token : Nat"
    expected := 9
    status := "tier-warning"
    marker := "WARNING tier axiom" }
]

private def hasSubstr (text needle : String) : Bool :=
  needle.isEmpty || (text.splitOn needle).length > 1

private def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Capture the complete lowercase host address, with a word boundary. -/
private def findAddressAfter? (text prefixStr : String) : Option String := Id.run do
  let parts := text.splitOn prefixStr
  for seg in parts.drop 1 do
    let cs := seg.toList
    if cs.length ≥ Address.hexLen then
      let hex := cs.take Address.hexLen
      let rest := cs.drop Address.hexLen
      let boundary := match rest.head? with
        | none => true
        | some c => !isWordChar c
      if boundary && hex.all isLowerHex then
        return some (String.ofList hex)
  return none

#guard findAddressAfter? ("host " ++ toString Address.zero) "host " == some (toString Address.zero)
#guard findAddressAfter? ("host " ++ String.ofList (List.replicate 64 'a')) "host " == none
#guard findAddressAfter? ("host " ++ toString Address.zero ++ "0") "host " == none

private def endsWithBytes (haystack suffix : ByteArray) : Bool :=
  suffix.size ≤ haystack.size &&
    haystack.extract (haystack.size - suffix.size) haystack.size == suffix

private def runCmd (cmd : String) (args : Array String) (code : UInt32 := 0)
    (marker : String := "") : IO String := do
  let out ← IO.Process.output { cmd := "timeout", args := #["120", cmd] ++ args }
  let combined :=
    if out.stderr.isEmpty then out.stdout
    else if out.stdout.isEmpty then out.stderr
    else out.stdout ++ "\n" ++ out.stderr
  if out.exitCode != code || !hasSubstr combined marker then
    throw <| IO.userError s!"{cmd} {args} expected exit {code} with {repr marker}, got {out.exitCode}\n{combined}"
  return combined

private def jsonFloat (obj : Lean.Json) (field : String) : IO Float := do
  let val ← IO.ofExcept (obj.getObjVal? field)
  match val with
  | .num n => return n.toFloat
  | other => throw <| IO.userError s!"expected numeric field {field}, got {other}"

/-- Check the live compiler refusal and independently exercise the checker
on a well-formed, unsupported axiom. The compiler emits only the typing-tier
template. The negative fixture is local to this test and is never certified. -/
private def unsupportedFixture (dir source artifact : FilePath) : IO Unit := do
  let compiler := (binDir / "ix-compile").toString
  let args := #["--local", "--no-build", "--workers", "2", "--out", artifact.toString]
  let _ ← runCmd compiler (#[source.toString] ++ args) (code := 1)
    (marker := "non-standard axiom (HostCompatibility.extraNatural)")
  if ← artifact.pathExists then throw (IO.userError "refused compiler input emitted an artifact")
  let template := dir / "AxiomTemplate.lean"
  IO.FS.writeFile template "namespace HostCompatibility\nunsafe axiom extraNatural : Nat\nend HostCompatibility\n"
  let _ ← runCmd compiler (#[template.toString] ++ args)
  let env ← IO.ofExcept (Ixon.deEnv (← IO.FS.readBinFile artifact))
  let some (name, row) := env.named.toList.find? (fun p => toString p.1 == "HostCompatibility.extraNatural")
    | throw (IO.userError "missing template name")
  let some lazy := env.consts[row.addr]? | throw (IO.userError "missing template axiom")
  let original ← IO.ofExcept lazy.get
  let .axio ax := original.info | throw (IO.userError "expected axiom")
  unless ax.isUnsafe do throw (IO.userError "expected typing-tier template")
  let negative := { original with info := .axio { ax with isUnsafe := false } }
  let addr := Address.admissionHash (Ixon.serConstant negative)
  let fixture := { env with
    consts := (env.consts.erase row.addr).insert addr (Ixon.LazyConstant.ofConstant negative)
    named := env.named.insert name { row with addr }
    main := env.main.map (fun a => if a == row.addr then addr else a) }
  IO.FS.writeBinFile artifact (← IO.ofExcept (Ixon.serEnv fixture))

private def checkCase (dir : FilePath) (c : DiffCase) : IO Unit := do
  let source := dir / s!"{c.name}.lean"
  let artifact := dir / s!"{c.name}.ixe"
  let receipt := dir / s!"{c.name}.ixhc"
  let timings := dir / s!"{c.name}.json"
  IO.FS.writeFile source s!"namespace HostCompatibility\n{c.body}\nend HostCompatibility\n"
  let _ ← runCmd "lean" #["-DwarningAsError=true", source.toString]
  if c.name == "UserAxiom" then
    unsupportedFixture dir source artifact
  else
    discard <| runCmd (binDir / "ix-compile").toString
      #[source.toString, "--local", "--no-build", "--workers", "2", "--out", artifact.toString]
  let ixck := (binDir / "ixck").toString
  let checker : Array String := #["check", artifact.toString, "--workers", "2"]
  -- The quiet path admits first. JSON requests declaration diagnostics first.
  let _ ← runCmd ixck checker (code := c.expected) (marker := c.marker)
  let output ← runCmd ixck (checker ++ #["--bench-out", timings.toString, "--host-v1", "--host-out", receipt.toString])
    (code := c.expected) (marker := c.marker)
  let timingsJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile timings))
  let row ← IO.ofExcept (timingsJson.getObjVal? "env")
  let rowStatus ← IO.ofExcept (row.getObjValAs? String "status")
  let checkTime ← jsonFloat row "check-time"
  let inputTime ← jsonFloat row "input-time"
  let runTime ← jsonFloat row "run-time"
  let prepareTime ← jsonFloat row "prepare-time"
  if rowStatus != c.status ||
     checkTime + 0.002 < inputTime + runTime ||
     runTime + 0.002 < prepareTime then
    throw <| IO.userError s!"{c.name} inconsistent verdict or timing row {row}"
  if c.expected == 8 then
    if ← receipt.pathExists then
      throw <| IO.userError s!"{c.name} issued a receipt for an unsupported input"
    let _ ← runCmd ixck (checker ++ #["--allow-declined"])
      (code := 8) (marker := "uncertified per-record verdict")
  else if c.expected == 9 then
    let some warning := findAddressAfter? output "WARNING tier axiom "
      | throw (IO.userError "missing full tier axiom address")
    let v2 := dir / s!"{c.name}.v2.ixhc"
    let second ← runCmd ixck (checker ++ #["--host-out", v2.toString])
      (code := 9) (marker := "host statement output suppressed")
    unless hasSubstr second s!"WARNING tier axiom {warning}" do
      throw (IO.userError "tier warning differs across receipt modes")
    for (report, path) in [(output, receipt), (second, v2)] do
      if (← path.pathExists) || hasSubstr report "host admission statement:" ||
          !hasSubstr report "host statement output suppressed" then
        throw (IO.userError "a tier warning must suppress host receipts")
  else
    let some stmtAddr := findAddressAfter? output "host admission statement: "
      | throw <| IO.userError s!"{c.name} missing receipt address"
    let replay ← runCmd ixck
      #["verify-host", "--v1", stmtAddr, artifact.toString, "--statement-file", receipt.toString]
      (code := c.expected) (marker := "published names not compared")
    unless hasSubstr replay "admission replayed" do throw (IO.userError "missing v1 verdict")
    -- V2 is the default on `--host-out` and `verify-host`, replaying under independent policy and limits.
    let v2 := dir / s!"{c.name}.v2.ixhc"
    let issued ← runCmd ixck (checker ++ #["--host-out", v2.toString])
      (code := c.expected) (marker := "IXHC v2, checker build")
    let some v2Addr := findAddressAfter? issued "host admission statement: "
      | throw <| IO.userError s!"{c.name} v2 missing receipt address"
    let v2Bytes ← IO.FS.readBinFile v2
    let v1Bytes ← IO.FS.readBinFile receipt
    unless endsWithBytes v2Bytes v1Bytes do
      throw <| IO.userError s!"{c.name} v2 omitted or changed the canonical v1 statement"
    let verify : Array String := #["verify-host", v2Addr, artifact.toString, "--statement-file", v2.toString]
    let _ ← runCmd ixck (verify ++ #["--workers", "2"])
      (code := c.expected) (marker := "admission replayed")
    let _ ← runCmd ixck (verify ++ #["--v1"]) (code := 3) (marker := "unsupported version")
    let _ ← runCmd ixck (verify ++ #["--workers", "3"])
      (code := 3) (marker := "limits or pin policy differs")
  if c.name == "Conversion" then
    let _ ← runCmd ixck (checker ++ #["--allow-declined"])
      (code := 4) (marker := "uncertified per-record verdict")
    let _ ← runCmd ixck (checker ++ #["--max", "1"])
      (code := 4) (marker := "uncertified per-record verdict")
  IO.println s!"{c.name} passed Lean and gave the expected IxCK verdict {c.status}"

private def mkTempDirUnderLake : IO FilePath := do
  IO.FS.createDirAll ".lake"
  let out ← IO.Process.output { cmd := "mktemp", args := #["-d", ".lake/ixck-diff.XXXXXX"] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"mktemp failed: {out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

def run : IO UInt32 := do
  let tmp ← mkTempDirUnderLake
  try
    -- An earlier failure must not hide the remaining verdicts. Every
    -- original expectation remains required for success.
    let mut failed := 0
    for c in cases do
      try
        checkCase tmp c
      catch err =>
        IO.eprintln s!"{c.name} failed. {err}"
        failed := failed + 1
    if failed != 0 then
      IO.eprintln s!"{failed} of {cases.length} IxCK differential cases failed"
      return 1
    return 0
  finally
    try IO.FS.removeDirAll tmp catch _ => pure ()

end CheckIxckDifferential

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => CheckIxckDifferential.run
  | _ =>
    IO.eprintln "usage: CheckIxckDifferential.lean"
    return 2
