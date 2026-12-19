import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk9b2_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env9b1 (chunk9b2.map (·, true)) = .ok synthEnv :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
