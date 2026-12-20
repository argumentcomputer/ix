import Ix.IxVM.ClaimHarness
import Ix.Address.Admission

/-! # Default table for profiling the compiled IxVM

Every typing shard assumes the same binding. The separate binding run
needs the records of all bound roles, even the roles unused by the sample.
-/

open IxVM.ClaimHarness

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "expected INPUT.ixe OUTPUT.ixe")
  let (base, _) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta (← IO.FS.readBinFile src))
  let table ← IO.ofExcept Ix.Kernel.Reader.defaultTableBytes
  let env ← IO.ofExcept (withRoleTable base table)
  let some roles := Ix.Kernel.RoleTable.ofBytes table | throw (IO.userError "invalid default table")
  for (role, a) in roles.bound do
    unless env.consts.contains a do
      throw (IO.userError s!"missing default binding record for {role.leanName}")
  IO.FS.writeBinFile dst (← IO.ofExcept (Ixon.serEnv env))
