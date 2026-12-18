import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk5b_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env5a (chunk5b.map (·, true)) = .ok env5b :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
