import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk1a_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences Env.empty (chunk1a.map (·, true)) = .ok env1a :=
  checkDeclsFastLeq_refines (eq_ok_env_of_isOkEnv (by decide +kernel))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk1b_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env1a (chunk1b.map (·, true)) = .ok env1b :=
  checkDeclsFastLeq_refines (eq_ok_env_of_isOkEnv (by decide +kernel))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem chunk2_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env1b (chunk2.map (·, true)) = .ok env2 :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

end Ix.Kernel.Binding
