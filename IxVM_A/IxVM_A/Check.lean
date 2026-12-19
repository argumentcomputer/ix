import Aiur.Execution.Interface
import IxVM_A.Source

/-! Native parity checks against full module preparation. The input is read from
Lean's imported declaration metadata, without another set of function constants. -/

namespace IxVM_A.Check

/-- The assembled program references the declared functions, rather than
embedding another copy of their ASTs. -/
def checkDefinitions (env : Lean.Environment) : IO Bool := do
  let some functions := env.find? ``IxVM_A.functions
    | throw (IO.userError "missing IxVM_A.functions")
  let some program := env.find? ``IxVM_A.program
    | throw (IO.userError "missing IxVM_A.program")
  let used := functions.value!.getUsedConstants
  let named := IxVM_A.program.functions.all fun f => used.contains (IxVM_A.Elab.functionName f.name)
  let assembled := program.value!.getUsedConstants.contains ``IxVM_A.functions
  IO.println s!"[ixvm-source] named definitions {named}, program references {assembled}"
  return named && assembled

def checkPreparation (env : Lean.Environment) : IO Bool := do
  let input ← IO.ofExcept (IxVM_A.Elab.moduleProgram env)
  let prepared ← IO.ofExcept (Aiur.Modules.prepare input [IxVM_A.entry])
  let src := prepared.environment.source
  let program := src.program == IxVM_A.program
  let tables := src.tables == IxVM_A.coreTables
  let entries := prepared.entries == [IxVM_A.entry]
  let prepExport ← IO.ofExcept prepared.exportExecution
  let chkExport ← IO.ofExcept (IxVM_A.source.exportExecution [IxVM_A.entry])
  let exported := prepExport.bytecode == chkExport.bytecode &&
    prepExport.interfaces == chkExport.interfaces
  IO.println s!"[ixvm-source] program {program}, static tables {tables}, entries {entries}, export {exported}"
  return program && tables && entries && exported

end IxVM_A.Check
