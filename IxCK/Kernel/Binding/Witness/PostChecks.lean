import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_wf_ok : envWFCheck synthTrie synthEnv = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_bk_ok : baseKitCheck synthEnv = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_strLitSupported : Ix.Kernel.strLitSupported synthEnv = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_iff_ok : iffEnvCheck synthEnv = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem synthEnv_ne_ok : nonemptyEnvCheck synthEnv = true := by
  decide +kernel

end Ix.Kernel.Binding
