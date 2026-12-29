import IxDE.Git.Cli
import IxDE.Git.Proof
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDE.Git.ProofCli` — Compile-Time Axiom & Zero-JSON Import Fence Covering `IxDE.Git.Cli` (`P2-7`)

Closes `P2-7`: extends `#guard_module_axioms_under IxDE.Git` AND the Zero-JSON import fence
to cover `IxDE.Git.Cli` explicitly (kept separate from `IxDE.Git` / `IxDE.Git.Proof` so
`IxDETests.GitTest` does not collide with `IxDE.Git.Cli`'s top-level `main`), and verifies
key fail-closed `parseCliArgs` properties (`P2-6`) strictly under standard axioms.
-/

set_option autoImplicit false

namespace IxDE.Git.ProofCli

open IxDE.Git.Cli

/-- `--` end-of-options preserves leading-`-` positional argument without dropping it (`P2-6`). -/
theorem parseCliArgs_double_dash_preserves_arg :
    parseCliArgs ["--object-format"] ["--bare"] ["--bare", "--", "-weird-repo"] =
      .ok { positionals := ["-weird-repo"], valueFlags := [], boolFlags := ["--bare"] } := by
  rfl

/-- Unknown long `--flag` fails closed (`P2-6`). -/
theorem parseCliArgs_rejects_unknown_long_flag :
    (parseCliArgs ["--store"] [] ["--bogus=1", "repo"]).isOk = false := by
  rfl

/-- Unknown short `-x` flag fails closed (`P2-6`). -/
theorem parseCliArgs_rejects_unknown_short_flag :
    (parseCliArgs ["--store"] [] ["-x", "repo"]).isOk = false := by
  rfl

/-- Duplicate value flags fail closed (`P2-6`). -/
theorem parseCliArgs_rejects_duplicate_flag :
    (parseCliArgs ["--store"] [] ["--store=a", "--store=b", "repo"]).isOk = false := by
  rfl

#guard_module_axioms_under IxDE.Git

/--
info: 'IxDE.Git.ProofCli.parseCliArgs_double_dash_preserves_arg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms parseCliArgs_double_dash_preserves_arg

/--
info: 'IxDE.Git.ProofCli.parseCliArgs_rejects_unknown_long_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms parseCliArgs_rejects_unknown_long_flag

/--
info: 'IxDE.Git.ProofCli.parseCliArgs_rejects_unknown_short_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms parseCliArgs_rejects_unknown_short_flag

/--
info: 'IxDE.Git.ProofCli.parseCliArgs_rejects_duplicate_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms parseCliArgs_rejects_duplicate_flag

-- Compile-time Zero-JSON Import Fence across EVERY `IxDE.Git*` module INCLUDING `IxDE.Git.Cli`!
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.Git == m || (`IxDE.Git).isPrefixOf m
  if !mods.contains `IxDE.Git.Cli then
    throwError m!"IxDE.Git.ProofCli zero-JSON fence: expected IxDE.Git.Cli in module set, got {mods}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxDE.Git.ProofCli zero-JSON fence: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxDE.Git.ProofCli zero-JSON fence: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxDE.Git.ProofCli zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

end IxDE.Git.ProofCli
