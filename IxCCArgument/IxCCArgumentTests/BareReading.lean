import IxCCArgument.EnvAdmission

/-!
# The bare reading on the committed corpus (`IxCCArgumentTests.BareReading`)

Evidence for `plans/BRIDGE-V2.md`, option (i): what changes if `readEnv` reads the logical records
with IxCK's bare reader (`Ix.Kernel.Admission.readStreamBare`, IxVM's `prepareBare` reader: no
in-process models, hence no projection rewrite) and installs with IxCK's own phase A
(`IxCC.Correct.installDecls`). For every role-bound `.ixe` under `IxCC/fixtures` that `readEnv`
reads: whether the two readers produce the same declarations, and whether IxCK's install accepts
the bare declarations and installs the same environment.

Run: `lake -d IxCCArgument build IxCCArgumentTests.BareReading`.
-/

set_option autoImplicit false

namespace IxCC.Argument.Tests.Bare

/-- The fixtures directory, from the repository root or the package directory. -/
def fixturesDir : IO System.FilePath := do
  for base in ["", "../", "../../"] do
    let p : System.FilePath := base ++ "IxCC/fixtures"
    if ← p.isDir then return p
  throw (IO.userError "fixtures not found")

inductive Verdict where
  | same            -- same declarations (so the same installed environment)
  | sameEnv         -- other declarations, the same installed environment
  | otherEnv        -- other declarations, both installs accept, other environments
  | bareRefused (why : String)
  | skipped (why : String)

/-- One closure: the full and the bare reading, compared. -/
def compareOne (p : System.FilePath) : IO Verdict := do
  let bytes ← IO.FS.readBinFile p
  let .ok env := IxCC.Ixon.V3.decodeAnonymousEnv bytes | return .skipped "does not decode"
  let limits := IxCC.Src.KernelFront.defaultLimits
  let .ok r := IxCC.Correct.readEnv env limits | return .skipped "readEnv refuses"
  let .ok pr := IxCC.Src.KernelFront.prepare env limits | return .skipped "prepare refuses"
  let .ok constants := Ix.Kernel.Admission.decodeWithin limits pr.records
    | return .skipped "decode refuses"
  let hints := IxCC.Src.KernelFront.HintTable.of env.hints constants
  let blobs := IxCC.Src.KernelFront.blobsOf env
  let logical := (Ix.Kernel.Admission.partitionTier constants).1
  let hash := IxCC.Src.KernelFront.hash
  let .ok (_, full) := Ix.Kernel.Admission.readStream hash pr.table pr.pre logical blobs
      hints.lookup | return .skipped "readStream refuses"
  match Ix.Kernel.Admission.readStreamBare hash pr.table pr.pre logical blobs hints.lookup with
  | .error e => return .bareRefused s!"readStreamBare: {e}"
  | .ok (ev, bare) =>
    if decide (full = bare) then return .same
    match IxCC.Correct.installDecls ev (Ix.Kernel.Frontend.preparePrelude pr.pre.ix bare)
        limits.fold with
    | .error (_, i) => return .bareRefused s!"IxCK's install declines declaration {i}"
    | .ok kenv =>
      if decide (kenv.consts = r.kenv.consts) then return .sameEnv else return .otherEnv

#eval show IO Unit from do
  let dir ← fixturesDir
  let files := ((← dir.walkDir).filter (·.extension == some "ixe")).qsort
    (·.toString < ·.toString)
  let mut same := 0
  let mut sameEnv := 0
  let mut other := 0
  let mut refused : Array String := #[]
  let mut skipped := 0
  for p in files do
    match ← compareOne p with
    | .same => same := same + 1
    | .sameEnv => sameEnv := sameEnv + 1
    | .otherEnv => other := other + 1; IO.println s!"  {p}: other environment"
    | .bareRefused why => refused := refused.push s!"{p}: {why}"
    | .skipped _ => skipped := skipped + 1
  IO.println s!"bare reading over {files.size} closures ({skipped} not read by readEnv): \
    {same} same declarations, {sameEnv} other declarations but the same environment, \
    {other} other environments, {refused.size} refused by the bare reading"
  for x in refused do IO.println s!"  refused: {x}"

end IxCC.Argument.Tests.Bare
