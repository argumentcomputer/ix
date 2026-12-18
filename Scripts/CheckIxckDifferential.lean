import Lean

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

/-- Match `<prefixStr>([a-f0-9]{64})\b` in `text`, returning the 64-hex capture. -/
private def findHex64After? (text prefixStr : String) : Option String := Id.run do
  let parts := text.splitOn prefixStr
  for seg in parts.drop 1 do
    let cs := seg.toList
    if cs.length ≥ 64 then
      let hex := cs.take 64
      let rest := cs.drop 64
      let boundary := match rest.head? with
        | none => true
        | some c => !isWordChar c
      if boundary && hex.all isLowerHex then
        return some (String.ofList hex)
  return none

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

private def checkCase (dir : FilePath) (c : DiffCase) : IO Unit := do
  let source := dir / s!"{c.name}.lean"
  let artifact := dir / s!"{c.name}.ixe"
  let receipt := dir / s!"{c.name}.ixhc"
  let timings := dir / s!"{c.name}.json"
  IO.FS.writeFile source s!"namespace HostCompatibility\n{c.body}\nend HostCompatibility\n"
  let _ ← runCmd "lean" #["-DwarningAsError=true", source.toString]
  let _ ← runCmd (binDir / "ix-compile").toString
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
  else
    let some stmtAddr := findHex64After? output "host admission statement: "
      | throw <| IO.userError s!"{c.name} missing receipt address"
    let replay ← runCmd ixck
      #["verify-host", "--v1", stmtAddr, artifact.toString, "--statement-file", receipt.toString]
      (code := c.expected) (marker := "published names not compared")
    if c.expected == 9 then
      let some warnHex := findHex64After? output "WARNING tier axiom "
        | throw <| IO.userError s!"{c.name} missing tier warning"
      let fullWarning := s!"WARNING tier axiom {warnHex}"
      unless hasSubstr replay fullWarning do
        throw <| IO.userError s!"{c.name} inconsistent tier warning on replay"
    -- V2 is the default on `--host-out` and `verify-host`, replaying under independent policy and limits.
    let v2 := dir / s!"{c.name}.v2.ixhc"
    let issued ← runCmd ixck (checker ++ #["--host-out", v2.toString])
      (code := c.expected) (marker := "IXHC v2, checker build")
    let some v2Addr := findHex64After? issued "host admission statement: "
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
    for c in cases do
      checkCase tmp c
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
