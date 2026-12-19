import Lean
import IxMP.Spec
import IxMP.Word

/-! # Structural guards for IxMP

Checked when this module is built (it is part of the proof aggregate `IxCCTests.Proofs`):

* **`IxMP.Spec` imports nothing beyond Lean's prelude `Init`**, so that every backend (the x86
  compiler, the Aiur backend, the IxVM refinement) can import it: every module in its import
  closure is `Init` or under it, or a module of `IxMP.Spec`.
* **`IxMP.Word` imports nothing beyond `Init` and `IxMP.Spec`**: the word layer is ordinary Lean
  over `UInt64`, with no dependency on the compiler (in particular not on `IxCC.BigNat.LimbOps`,
  whose primitives do not run on the certified route).

The closure is read from the environment header, whose modules are listed after their imports. -/

namespace IxCCTests.Fences.IxMPGuards

open Lean Elab Command

/-- The modules `root` imports, transitively (with `root`). -/
def importClosure (env : Environment) (root : Name) : Array Name := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut need : Array Name := #[root]
  for i in [0:names.size] do
    let j := names.size - 1 - i
    if need.contains names[j]! then
      for imp in data[j]!.imports do
        unless need.contains imp.module do
          need := need.push imp.module
  return need

/-- Fail unless every module `root` imports satisfies `ok`. -/
def requireClosure (root : Name) (ok : Name → Bool) (what : String) : CommandElabM Unit := do
  let env ← getEnv
  unless env.header.moduleNames.contains root do
    throwError m!"{root} is not imported"
  let closure := importClosure env root
  for m in closure do
    unless ok m do
      throwError m!"{root} imports {m}: {what}"

#eval requireClosure `IxMP.Spec
  (fun m => (`Init).isPrefixOf m || (`IxMP.Spec).isPrefixOf m)
  "IxMP.Spec may import only Lean's Init and its own modules"

#eval requireClosure `IxMP.Word
  (fun m => (`Init).isPrefixOf m || (`IxMP.Spec).isPrefixOf m || m == `IxMP.Word)
  "IxMP.Word may import only Lean's Init and IxMP.Spec"

/- Controls: the walk finds the word layer's own imports and Lean's prelude, and it does see a
module outside `Init` when one is imported (here, in the closure of Lean's elaborator). -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let c := importClosure env `IxMP.Word
  unless c.contains `IxMP.Spec.Word && c.contains `Init.Prelude do
    throwError "control: the closure of IxMP.Word misses its imports"
  let l := importClosure env `Lean.Elab.Command
  unless l.any (fun m => !(`Init).isPrefixOf m) do
    throwError "control: the closure walk does not see modules outside Init"

end IxCCTests.Fences.IxMPGuards
