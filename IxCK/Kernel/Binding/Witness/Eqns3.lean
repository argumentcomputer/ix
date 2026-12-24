import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_eqns3_ok :
    eqnsBatch3.all (roleShapeCheck synthTrie synthEnv 128) = true := by
  decide +kernel

end Ix.Kernel.Binding
