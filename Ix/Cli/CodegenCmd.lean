module
public import Cli
public import Ix.IxVM.RoleSpecGen
public import Ix.RoleBinding.RustSpecGen
public import Ix.Cli.FormalAiur
public import Ix.Cli.Options

/-! # `ix dev codegen`: Role Specification & Formal Aiur Codegen CLI

Renders or checks the shared role specification shape fixture derived from IxCK
(`Tests/Fixtures/role-binding-v2/spec-shape.tsv` and `IxVM_A/IxVM_A/Source/KernelRoleSpec.lean`).
With `-o` / `--out DIR` (unless `--check` is set), also writes generated Rust native executors
(and with `--cuda`, CUDA trace writers) under `DIR`. -/

public section

namespace Ix.Cli.CodegenCmd

open Ix.Cli.Options

def emitRustRoleSpecs (checkOnly : Bool) : IO Bool := do
  let formalAiur ← IO.ofExcept IxVM.RoleSpecGen.renderFormalAiur
  let outputs := #[
    ("Tests/Fixtures/role-binding-v2/spec-shape.tsv", IxVM.RoleSpecGen.renderSpecShapeTsv),
    ("IxVM_A/IxVM_A/Source/KernelRoleSpec.lean", formalAiur)]
  let mut ok := true
  for (path, contents) in outputs do
    if checkOnly then
      let existing ← try pure (some (← IO.FS.readFile path)) catch _ => pure none
      if existing == some contents then
        IO.println s!"[codegen --check] {path} up to date"
      else
        IO.eprintln s!"[codegen --check] {path} STALE: re-run `ix dev codegen` and commit the result."
        if let some text := existing then
          IO.eprintln s!"[codegen --check] {path}: {IxVM.RoleSpecGen.firstDifference contents text}"
        ok := false
    else
      writeAtomicString path contents
      IO.println s!"[codegen] wrote {path}"
  return ok

def runCodegenCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  let checkOnly := p.hasFlag "check"
  if checkOnly && p.hasFlag "out" then
    p.printError "error: --check cannot be combined with -o/--out (check mode never writes files)"
    return exitUsage
  let ok ← emitRustRoleSpecs checkOnly
  if let some out := p.flag? "out" then
    FormalAiur.writeGenerated p (out.as! String) (p.hasFlag "cuda")
  return if ok then exitOk else exitError

end Ix.Cli.CodegenCmd

open Ix.Cli.CodegenCmd Ix.Cli.Options in
def codegenCmd : Cli.Cmd :=
  withFlags `[Cli|
    "codegen" VIA runCodegenCmd;
    "Emit or verify IxCK role-binding fixtures; with -o/--out, also write generated Rust native/CUDA Aiur executors."

    FLAGS:
      "check"; "Compare emitted role-spec fixtures against disk and exit 0 if identical, 1 otherwise (mutually exclusive with -o/--out)."
      "cuda";  "With -o/--out, also write CUDA trace writers."
  ] (#[
    outFlag "Write the certified Aiur programs' generated Rust sources under this directory."
  ] ++ ixvmBackendFlags ++ aggrBackendFlags ++ verifierArtifactFlags)

end
