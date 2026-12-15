module
public import Cli
public import Ix.IxVM.RoleSpecGen
public import Ix.RoleBinding.RustSpecGen
public import Ix.Cli.FormalAiur

/-! # `ix codegen`: Role Specification & Formal Aiur Codegen CLI

Renders the shared role specification shape fixture derived from the verified IxCK
specification data (`Tests/Fixtures/role-binding-v2/spec-shape.tsv`), and IxVM's
`KernelRoleSpec.lean`, which is rebuilt from the specification digest's bytes alone
(`IxVM.RoleSpecGen.renderFromBytes`). `--check` fails when a file on disk differs so the
rendered circuit specification and digest cannot drift apart (`Scripts/CheckFormal.lean`
runs it). With `--out DIR`, also writes the native executors (`native/<name>.rs`) and (with `--cuda`)
the CUDA trace writers (`cuda/<name>/`) of the certified IxVM (default compiled `IxVM-C`, or
`--ixvm-a`), recursive verifier, and aggregation programs under `DIR` for inspection — the
same sources `lake build ix` generates into `crates/formal-generated` via
`crates/ix-prover/src/codegen.rs`. Programs come from the artifact cache or are compiled on a
miss. -/

public section

namespace Ix.Cli.CodegenCmd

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
        IO.eprintln s!"[codegen --check] {path} STALE: re-run `ix codegen` and commit the result."
        if let some text := existing then
          IO.eprintln s!"[codegen --check] {path}: {IxVM.RoleSpecGen.firstDifference contents text}"
        ok := false
    else
      IO.FS.writeFile path contents
      IO.println s!"[codegen] wrote {path}"
  return ok

def runCodegenCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return 1
  let checkOnly := p.hasFlag "check"
  let ok ← emitRustRoleSpecs checkOnly
  if let some out := p.flag? "out" then
    FormalAiur.writeGenerated p (out.as! String) (p.hasFlag "cuda")
  return if ok then 0 else 1

end Ix.Cli.CodegenCmd

open Ix.Cli.CodegenCmd in
def codegenCmd : Cli.Cmd := `[Cli|
  "codegen" VIA runCodegenCmd;
  "Emit or verify the role-binding specification fixtures derived from IxCK. With --out, also write the certified Aiur programs' generated native executors (and with --cuda their CUDA trace writers) for inspection."

  FLAGS:
    "check"; "Compare emitted fixtures against disk and exit 0 if identical, 1 otherwise."
    "out" : String; "Write the certified Aiur programs' generated sources under this directory."
    "cuda"; "With --out, also write the CUDA trace writers."
    "aiur-artifact" : String; "With --out, use this trusted IxVM artifact (admitted as compiled IxVM-C by default, or as Aiur-authored IxVM-A with --ixvm-a)."
    "aiur-artifact-digest" : String; "Refuse an IxVM artifact whose BLAKE3 digest is not this one."
    "ixvm-a"; "Use the isolated independent-TCB Aiur-authored IxVM-A backend instead of the default compiled IxVM-C backend."
    "ixvm-compiled" : String; "With --out, override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` (or --ixvm-compiled-pin) fail-closed."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for default compiled IxVM-C / --ixvm-compiled (default: `<--ixvm-compiled>.pin.json`)."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes (or IX_IXVM_COMPILED_PIN_DIGEST)."
    "ixvm-compiled-digest" : String; "Refuse a compiled IxVM-C artifact whose BLAKE3 digest is not these 64 hex digits (or IX_IXVM_COMPILED_DIGEST)."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key (or IX_IXVM_COMPILED_VK_DIGEST)."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index (checked against the loaded artifact and/or `ixvm-c` pin)."
    "allow-uncertified-ixvm"; "With default compiled IxVM-C (or --ixvm-compiled): explicitly opt in to an uncertified compiled IxVM artifact."
    "dev-keys"; "With --out and an explicit custom compiled IxVM-C override (--ixvm-compiled, --aiur-artifact, or non-pinned IX_IXVM_COMPILED_ARTIFACT): allow an unpinned compiled IxVM artifact (bare --dev-keys cannot bypass the committed ixvm-c pin; unsupported with --ixvm-a; not production-secure)."
    "aggr-artifact" : String; "With --out, use this trusted aggregation artifact instead of compiling one."
    "aggr-artifact-digest" : String; "Refuse an aggregation artifact whose BLAKE3 digest is not this one."
    "fixed-ixvm-vk"; "With --out, allow --aggr-artifact / IX_AGGR_ARTIFACT to override the fixed kind=0 IxVM verifying-key aggregation circuit (`aggregation_fixed`, MultiStark.FixedIxvmKey)."
    "dynamic-aggr"; "Accepted for CLI symmetry (`--out` always emits both `aggregation` and `aggregation_fixed` native executors)."
    "verifier-artifact" : String; "With --out, use this trusted recursive verifier artifact instead of compiling one."
    "verifier-artifact-digest" : String; "Refuse a recursive verifier artifact whose BLAKE3 digest is not this one."
]

end
