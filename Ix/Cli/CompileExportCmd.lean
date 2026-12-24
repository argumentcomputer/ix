module
public import Cli
public import Ix.Common
public import Ix.CompileM
public import Ix.ModeCheck
public import Ix.CompileDriver
public import Ix.CompileCertified
public import Ix.RoleBinding.Compile
public import Ix.LeanExport
public import Ix.LeanExport.Compare
public import Ix.Cli.Options

/-!
  `ix compile-export <export.ndjson> [--out out.ixe]`: compile a Lean
  environment exported by `lean4export` (NDJSON format 3.1.0) to a bound
  Ixon `.ixe`, on ix's own toolchain.

  This is how a library elaborated by another Lean toolchain, older or newer
  than ix's, is compiled without building ix on that toolchain: its
  `lean4export` writes the declarations, and this command reads them
  (`Ix.LeanExport`) and runs the same pipeline as `ix compile-lean`
  (`Ix.CompileM.compileAndFinalize`): the certified compile, then the role
  binding (`finalize`), whose support and certificate theorems come from the
  export itself, so from that toolchain's `Init` and its
  `IxCK.Kernel.PinGen.Certs`. With `--certificates` the certificate theorems
  come from a second export of the same toolchain instead, for an export that
  does not carry them.

  The roles are bound where that toolchain's declarations put them, which can
  differ from ix's default role table: 4.35.0's `Decidable` has one
  constructor, so its `Int.decLt` sits elsewhere. So the compile does not check
  the published role names against the default table (`defaultRoles := false`);
  `finalize` checks them against the binding it generates from the export.

  The output matches the native compile of the same declarations in content
  (every constant, address and the role binding), not in metadata: an export
  carries no syntax-valued `mdata`, and one from an unpatched `lean4export`
  only one set of binder names and binder info per α-equivalence class of
  subterms (see `Ix.LeanExport`).
  `--compare <native.ixe>` checks the content against a native compile and
  reports the metadata differences.

  Exit codes: 0 success (and content exact, when compared); 1 a refused
  export, a pipeline error, a block failure, or a content difference; 2 usage.
-/

public section

open System (FilePath)
open Ix.Cli (rootCausesFirst)

namespace Ix.Cli.CompileExportCmd

/-- Read an export and report what it is. -/
def readExport (what : String) (path : String) : IO Ix.LeanExport.Imported := do
  let im ← Ix.LeanExport.importFile path
  let m := im.exportMeta
  IO.println s!"[compile-export] {what} {path}: {im.constants.size} declarations from Lean \
{m.leanVersion} ({m.leanGithash}), written by {Ix.LeanExport.exporterName} {m.exporterVersion}; \
{im.droppedSyntaxMData} syntax-valued metadata entries dropped"
  return im

def runCompileExportCmd (p : Cli.Parsed) : IO UInt32 := do
  let args : Array String := p.variableArgsAs! String
  let some (path : String) := args[0]?
    | p.printError "error: must specify <export.ndjson>"
      return 2
  let outPath := match p.flag? "out" with
    | some f => f.as! String
    | none => s!"{((FilePath.mk path).fileStem.getD "out").toLower}.ixe"
  let workers := match p.flag? "workers" with
    | some f => max 1 (f.as! Nat)
    | none => 32
  let canonWorkers := match p.flag? "canon-workers" with
    | some f => max 1 (f.as! Nat)
    | none => workers
  let installWorkers := match p.flag? "install-workers" with
    | some f => max 1 (f.as! Nat)
    | none => workers
  let t0 ← IO.monoMsNow
  let (exportMeta, env) ← do
    let exported ← readExport "export" path
    let env ← Ix.LeanExport.environment exported.constants
    pure (exported.exportMeta, env)
  -- The certificate theorems must be elaborated by the same toolchain.
  let certSource : IO Lean.Environment ← match p.flag? "certificates" with
    | none => pure (pure env)
    | some f =>
      let certs ← readExport "certificates" (f.as! String)
      unless certs.exportMeta.leanGithash == exportMeta.leanGithash do
        IO.eprintln s!"[compile-export] error: the certificates come from Lean \
{certs.exportMeta.leanVersion} ({certs.exportMeta.leanGithash}), the export from Lean \
{exportMeta.leanVersion} ({exportMeta.leanGithash})"
        return 1
      let certEnv ← Ix.LeanExport.environment certs.constants
      pure (pure certEnv)
  let constList := env.constants.toList
  let verbose := (← IO.getEnv "IX_VERBOSE").isSome || (← IO.getEnv "IX_COMPILE_DBG").isSome
  let log (s : String) : IO Unit := if verbose then IO.eprintln s!"[compile-export] {s}" else pure ()
  let (out, artifact, outSize) ← match ← Ix.CompileM.compileAndFinalize env constList workers
      (allowPartial := false) (log := log) (certSource := certSource) (defaultRoles := false)
      (modeCheck := Ix.ModeCheck.checkArtifact)
      (canonWorkers := canonWorkers) (installWorkers := installWorkers)
      (outPath? := some (FilePath.mk outPath)) with
    | .error e =>
      IO.eprintln s!"[compile-export] FAILED: {e}"
      return 1
    | .ok (out, .refused) =>
      let failures := out.failures.toMap
      IO.eprintln s!"[compile-export] error: {failures.size} constant(s) failed to compile; nothing written to {outPath}"
      for (n, e) in (rootCausesFirst failures.toList).take 8 do
        IO.eprintln s!"  [ungrounded] {n.pretty}: {(e.replace "\n" " ").take 200}"
      return 1
    | .ok (_, .failed e) => throw (IO.userError e)
    | .ok (out, .done artifact bytes) =>
      Ix.RoleBinding.Compile.writeAtomic (FilePath.mk outPath) bytes
      pure (out, artifact, bytes.size)
    | .ok (out, .written artifact writtenBytes) => pure (out, artifact, writtenBytes)
  let binding := match artifact.roleBinding with
    | some b => s!"role binding {b.address}"
    | none => "no role binding"
  IO.println s!"[compile-export] wrote {outSize} bytes to {outPath} ({out.inputs} input constants, \
{binding}) in {(← IO.monoMsNow) - t0}ms"
  if let some f := p.flag? "compare" then
    let nativePath := f.as! String
    let native ← IO.ofExcept (Ixon.deEnv (← IO.FS.readBinFile nativePath))
    let c := Ix.LeanExport.compare native artifact
    IO.println s!"[compile-export] compared with {nativePath}:"
    for line in c.report native artifact do IO.println s!"  {line}"
    unless c.contentExact do return 1
  return 0

end Ix.Cli.CompileExportCmd

open Ix.Cli.CompileExportCmd Ix.Cli.Options in
def compileExportCmd : Cli.Cmd :=
  withFlags `[Cli|
    "compile-export" VIA runCompileExportCmd;
    "Compile a Lean environment exported by lean4export (NDJSON 3.1.0) to a bound Ixon .ixe"

    FLAGS:
      workers           : Nat;    "Worker count for the parallel phases (default 32)."
      "canon-workers"   : Nat;    "Chunk/worker count for canonicalization (default: --workers). Lower values preserve more DAG sharing."
      "install-workers" : Nat;    "Worker count for KernelAnnotate phase A (default: --workers)."
      certificates      : String; "Secondary export of the same toolchain carrying certificate theorems (`IxCK.Kernel.PinGen.Certs`)."
      compare           : String; "Native `.ixe` compile to check content equality against (exit 1 if different)."

    ARGS:
      ...path : String; "The export (NDJSON, one record per line)."
  ] #[outFlag "Output `.ixe` path (default: lowercased input stem + `.ixe`)."]

end
