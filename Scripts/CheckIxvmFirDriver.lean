import Lean

/-! # Shipped-link FIR gate driver (`Scripts/CheckIxvmFirDriver.lean`)

Runs the shipped-link gate (`Scripts/CheckIxvmFir.lean`, compiled natively via
the `check-ixvm-fir` executable target in `IxCCAiur/lakefile.toml`): links the
pinned IxVM-C closure as the shipped artifact is built, evaluates the pinned
theorem's hypotheses on that link, checks the package against
`tools/ixvm-c.pin.json` and `tools/formal-aiur.keys`, and kernel-checks the
emitted linked binding bodies against `Scripts/CheckIxvmFir.lean.in`.

Pure Lean 4 replacement for `Scripts/CheckIxvmFir.sh` (eliminating fragile
`.rsp` grepping and manual `leanc` object linking).

Usage:
  `lean --run Scripts/CheckIxvmFirDriver.lean [--package IXVM-C.ixa] [CLOSURE.ixe [EQUATIONS.json]]`
  `--package` defaults to `$IX_IXVM_COMPILED_ARTIFACT`.
-/

namespace CheckIxvmFirDriver

open System (FilePath)

private def usage : String :=
  "usage: Scripts/CheckIxvmFirDriver.lean [--package IXVM-C.ixa] [CLOSURE.ixe [EQUATIONS.json]]\n" ++
  "  --package defaults to $IX_IXVM_COMPILED_ARTIFACT"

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

/-- Return `true` when `tools/ixvm-c.pin.json` pins a non-null `equations_blake3` string. -/
private def pinExpectsEquations (pinPath : FilePath) : IO Bool := do
  let text ← IO.FS.readFile pinPath
  let json ← IO.ofExcept (Lean.Json.parse text)
  match json.getObjVal? "equations_blake3" with
  | .ok (.str s) => return !s.isEmpty
  | _ => return false

private structure ParsedArgs where
  package? : Option String := none
  positional : List String := []

private def parseArgs : List String → ParsedArgs → Except String ParsedArgs
  | [], acc => .ok acc
  | "--package" :: p :: rest, acc => parseArgs rest { acc with package? := some p }
  | ["--package"], _ => .error usage
  | "-h" :: _, _ | "--help" :: _, _ => .error usage
  | arg :: rest, acc =>
    if arg.startsWith "-" then .error usage
    else parseArgs rest { acc with positional := acc.positional ++ [arg] }

def run (args : List String) : IO UInt32 := do
  let parsed ← match parseArgs args {} with
    | .ok p => pure p
    | .error msg =>
      IO.eprintln msg
      return 2
  if parsed.positional.length > 2 then
    IO.eprintln usage
    return 2
  let pkgStr ← match parsed.package? with
    | some p => pure p
    | none =>
      match ← IO.getEnv "IX_IXVM_COMPILED_ARTIFACT" with
      | some p =>
        if p.isEmpty then
          IO.eprintln "error: no IxVM-C package (pass --package or set IX_IXVM_COMPILED_ARTIFACT)"
          return 2
        else pure p
      | none =>
        IO.eprintln "error: no IxVM-C package (pass --package or set IX_IXVM_COMPILED_ARTIFACT)"
        return 2
  let packagePath ← IO.FS.realPath (FilePath.mk pkgStr)
  let root ← IO.FS.realPath (FilePath.mk ".")
  let work ← IO.FS.createTempDir
  try
    let (closurePath, equationsPath?) ← match parsed.positional with
      | [c, eq] =>
        pure (← IO.FS.realPath (FilePath.mk c), some (← IO.FS.realPath (FilePath.mk eq)))
      | [c] =>
        pure (← IO.FS.realPath (FilePath.mk c), none)
      | [] =>
        let closure := work / "verify.ixe"
        let equations := work / "verify.eq.json"
        let exportRoot := work / "ExportRoot.lean"
        IO.FS.writeFile exportRoot "import IxCCAiur.IxVM.Schedule\n"
        let wantEq ← pinExpectsEquations (root / "tools/ixvm-c.pin.json")
        let mut compileArgs : Array String := #[
          "-d", "IxCCAiur", "env", (root / ".lake/build/bin/ix").toString,
          "compile", "--no-build", exportRoot.toString,
          "--consts", "IxCCAiur.IxVM.verify",
          "--equations", "--word-equations",
          "--out", closure.toString
        ]
        if wantEq then
          compileArgs := compileArgs ++ #["--equations-out", equations.toString]
        runChecked "lake" compileArgs
        let eq? ← if wantEq && (← equations.pathExists) then pure (some equations) else pure none
        pure (closure, eq?)
      | _ =>
        IO.eprintln usage
        return 2
    -- Build the native `check-ixvm-fir` executable via Lake (eliminates fragile .rsp linking).
    runChecked "lake" #["-d", "IxCCAiur", "build", "check-ixvm-fir"]
    let verifyLean := work / "Verify.lean"
    let mut gateArgs : Array String := #[
      "-d", "IxCCAiur", "env",
      (root / "IxCCAiur/.lake/build/bin/check-ixvm-fir").toString,
      closurePath.toString
    ]
    if let some eq := equationsPath? then
      gateArgs := gateArgs.push eq.toString
    gateArgs := gateArgs ++ #[
      (root / "tools/ixvm-c.pin.json").toString,
      (root / "Scripts/CheckIxvmFir.lean.in").toString,
      verifyLean.toString,
      (root / "tools/ixvm-c-pgo.json").toString,
      (root / "tools/ixvm-c.certified-bindings.json").toString,
      packagePath.toString,
      (root / "tools/formal-aiur.keys").toString
    ]
    runChecked "lake" gateArgs
    runChecked "lake" #["-d", "IxCCAiur", "env", "lean", "-DwarningAsError=true", verifyLean.toString]
    IO.println "Linked FIR body checks passed"
    return 0
  finally
    try IO.FS.removeDirAll work catch _ => pure ()

end CheckIxvmFirDriver

def main (args : List String) : IO UInt32 :=
  CheckIxvmFirDriver.run args
