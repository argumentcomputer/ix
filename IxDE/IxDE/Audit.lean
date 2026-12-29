import IxDE.IxonData
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDE.Audit` — Axiom-Sweep & Zero-JSON Hygiene Fence

Compile-time audit gate for `IxDE.IxonData`:
1. `#guard_module_axioms_under IxDE.IxonData` checks every safe declaration in
   every `IxDE.IxonData.*` module depends ONLY on standard logical axioms
   `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 custom axioms,
   0 `Lean.ofReduceBool` / `native_decide`).
2. `#guard_kernel_axioms` pins exact axiom sets on every `IxDE.IxonData` theorem.
3. Zero-JSON import fence: verifies that NO `IxDE.IxonData.*` module imports
   `Lean.Data.Json` (directly or via `Lean.Data.Json.*`).
-/

set_option autoImplicit false

namespace IxDE.Audit

#guard_module_axioms_under IxDE.IxonData

#guard_kernel_axioms IxDE.IxonData.DataVal.beq_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.constSymbolAddr_size [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.compileData_address_size [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.compileData_deterministic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.decodeCompiled_rejects_tampered_address [propext, Classical.choice, Quot.sound]

/- Zero-JSON import gate: fails elaboration if any `IxDE.IxonData*` module
imports `Lean.Data.Json` (or any submodule of `Lean.Data.Json`). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ixdeMods := env.header.moduleNames.filter (fun m =>
    `IxDE.IxonData == m || (`IxDE.IxonData).isPrefixOf m)
  if ixdeMods.isEmpty then
    throwError "IxDE.Audit: expected at least one IxDE.IxonData module"
  let mut checked : Nat := 0
  for modName in ixdeMods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxDE.Audit: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxDE.Audit: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxDE.Audit: forbidden JSON import `{imp.module}` in `{modName}`"
    checked := checked + 1
  if checked < 5 then
    throwError m!"IxDE.Audit: expected >= 5 IxDE.IxonData modules checked, got {checked}"

end IxDE.Audit
