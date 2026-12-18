import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk4a_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env3b (chunk4a.map (·, true)) = .ok env4a :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk4b_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env4a (chunk4b.map (·, true)) = .ok env4b :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
