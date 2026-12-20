import Lean

/-!
# The uniform installer's first-order copy on gate G's fixtures

Runs the fixtures of `Tests/Ix/Kernel/InductiveGateInstall.lean` with that file's `install`
extended: on every block that reaches the uniform installer (`checkBlock`, after
`checkDeclU`'s anchor, shape, basis and parameter-count checks and `blockParts?`), it also runs
`Ix.Kernel.checkBlockFO` and `Ix.Kernel.checkDeclU` at the fast operations
(`fastOpsSilentNat true fastCheckFuel false`) and compares their verdicts and, on an accept,
the resulting environments.  A difference refuses the row with an internal error, so the
fixture table marks it; every comparison is also logged, and the summary counts them.

The fixture file is read from disk, its `install` replaced and its `main` run from an
appended `#eval`, all elaborated in this process with `Lean.Elab.runFrontend`.  Run from the
repository root, with the kernel's modules on `LEAN_PATH`:

    lake -d IxCK env lean --run Tests/Ix/Kernel/BlockFastInstall.lean

The exit code is `0` exactly when the fixture run passes, exercises acceptance and
refusal, and the first-order copy agrees with `checkDeclU` on every uniform block.
-/

open Lean

namespace BlockFastInstall

def fixturePath : System.FilePath := "Tests/Ix/Kernel/InductiveGateInstall.lean"

def installStart : String := "/-- The installer's entry on one declaration. -/"
def installStop : String := "/-- The installer's verdict is Lean's"
def mainLine : String := "def main : IO UInt32 := GateInstall.main"

/-- The fixture file's `install`, renamed `installPure`, and the comparing `install`. -/
def installDefs (log : System.FilePath) : String :=
  s!"def blockFastLog : System.FilePath := {repr log.toString}

/-- The fixture's own entry: `checkDeclU` at the verified pure operations. -/
def installPure (env : Ix.Kernel.Env .source) (d : Ix.Kernel.Declaration .source)
    (recs? : Option (Ix.Kernel.BlockRecords .source)) : Outcome :=
  match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env d recs? with
  | .ok env' => .accept env'
  | .error e =>
    let kind := match e with
      | .invalid _ => \"reject\"
      | .notImplemented _ => \"decline\"
      | .internal _ => \"internal\"
    .refuse kind (Ix.Kernel.CheckError.render toString e)

def silentTag : Ix.Kernel.SilentM .source (Ix.Kernel.Env .source) → String
  | .ok _ => \"accept\"
  | .error _ => \"refuse\"

def outcomeTag : Outcome → String
  | .accept _ => \"accept\"
  | .refuse k _ => k

def silentSame : Ix.Kernel.SilentM .source (Ix.Kernel.Env .source) →
    Ix.Kernel.SilentM .source (Ix.Kernel.Env .source) → Bool
  | .ok a, .ok b => Ix.Kernel.constantInfoListEqFO a.consts b.consts
  | .error _, .error _ => true
  | _, _ => false

/-- `checkBlockFO` on a declaration `checkDeclU` hands to the uniform installer. -/
def blockFO? (env : Ix.Kernel.Env .source) (d : Ix.Kernel.Declaration .source)
    (recs? : Option (Ix.Kernel.BlockRecords .source)) :
    Option (Ix.Kernel.SilentM .source (Ix.Kernel.Env .source)) :=
  if d.anchorMismatch?.isSome then none else
  match d with
  | .indDecl block nP =>
    match Ix.Kernel.checkIndShape (m := Ix.Kernel.SilentM .source) env.find? block with
    | .error _ => none
    | .ok _ =>
      match Ix.Kernel.basisPinHit block with
      | some _ => none
      | none =>
        if Ix.Kernel.indParamsOk nP block then
          (Ix.Kernel.blockParts? nP block).map fun p => Ix.Kernel.checkBlockFO recs? true env block p
        else none
  | _ => none

/-- The fixture's entry, compared on every uniform block with the first-order copy. -/
def installIO (env : Ix.Kernel.Env .source) (d : Ix.Kernel.Declaration .source)
    (recs? : Option (Ix.Kernel.BlockRecords .source)) : IO Outcome := do
  let o := installPure env d recs?
  match blockFO? env d recs? with
  | none => pure o
  | some fo =>
    let fast := Ix.Kernel.checkDeclU .verified
      (Ix.Kernel.fastOpsSilentNat true Ix.Kernel.fastCheckFuel false) [] env d recs?
    let agree := silentSame fo fast
    let names := match d with
      | .indDecl block _ => (block.head?.map fun (c : Ix.Kernel.ConstantInfo .source) => toString (repr c.toConstantVal.name)).getD \"?\"
      | _ => \"?\"
    IO.FS.withFile blockFastLog .append fun h =>
      h.putStrLn s!\"block \{if agree then \"agree\" else \"DIFFER\"} fo=\{silentTag fo} \\
        fast=\{silentTag fast} pure=\{outcomeTag o} \{names}\"
    if agree then pure o
    else pure (.refuse \"internal\" \"the first-order copy differs from checkDeclU at the fast operations\")

"

/-- The fixture file's text with `install` compared and `main` run. -/
def patched (src : String) (log : System.FilePath) : Except String String := do
  let [pre, rest] := src.splitOn installStart
    | throw s!"{fixturePath}: `install`'s docstring not found exactly once"
  let [_, post] := rest.splitOn installStop
    | throw s!"{fixturePath}: the docstring after `install` not found exactly once"
  let [pre2, post2] := post.splitOn mainLine
    | throw s!"{fixturePath}: the `main` line not found exactly once"
  let body := pre ++ installDefs log ++ installStop ++ pre2 ++ post2
  let callsRow := "let o := install (kEnv j) d"
  let callsDirect := "let o := install ⟨[]⟩ d none"
  unless (body.splitOn callsRow).length == 2 && (body.splitOn callsDirect).length == 2 do
    throw s!"{fixturePath}: the two `install` call sites not found exactly once each"
  let body := (body.replace callsRow "let o ← installIO (kEnv j) d").replace callsDirect
    "let o ← installIO ⟨[]⟩ d none"
  let header := "import IxCK.Kernel.Checker.BlockFast\n"
  let footer := s!"\n#eval show IO Unit from do\n  let rc ← GateInstall.main\n  \
    IO.FS.withFile GateInstall.blockFastLog .append fun h => h.putStrLn s!\"main \{rc}\"\n"
  pure (header ++ body ++ footer)

def main : IO UInt32 := do
  let src ← IO.FS.readFile fixturePath
  let (h, log) ← IO.FS.createTempFile
  h.flush
  let body ← match patched src log with
    | .ok b => pure b
    | .error e => do IO.eprintln e; return 2
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env? ← Elab.runFrontend body {} "BlockFastInstall.patched.lean" `BlockFastInstall
    (trustLevel := 1024)
  let lines := (← IO.FS.readFile log).splitOn "\n" |>.filter (· ≠ "")
  IO.FS.removeFile log
  let blocks := lines.filter (·.startsWith "block ")
  let differ := blocks.filter (·.startsWith "block DIFFER")
  for l in differ do IO.println l
  let rc? := (lines.find? (·.startsWith "main ")).map (·.drop 5 |>.toString)
  let accepted := blocks.filter fun l => (l.splitOn " fo=accept ").length > 1
  IO.println s!"first-order copy: {blocks.length} uniform blocks compared ({accepted.length} \
    accepted), {differ.length} differing; fixture main: {rc?.getD "did not finish"}"
  if accepted.isEmpty || !blocks.any (·.contains " fo=refuse ") then
    IO.eprintln "The first-order comparison requires both accepted and refused blocks."
    return 1
  let ok := env?.isSome && differ.isEmpty && rc? == some "0"
  return if ok then 0 else 1

end BlockFastInstall

def main : IO UInt32 := BlockFastInstall.main
