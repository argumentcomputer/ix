import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk6a_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env5c (chunk6a.map (·, true)) = .ok env6a :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk6b_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env6a (chunk6b.map (·, true)) = .ok env6b :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk7_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env6b (chunk7.map (·, true)) = .ok env7 :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
