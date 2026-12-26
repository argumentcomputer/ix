import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk3b_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env3a (chunk3b.map (·, true)) = .ok env3b :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
