import IxCK.Kernel.Binding.Witness.Chunks6a
import IxCK.Kernel.Binding.Witness.Chunks6b

namespace Ix.Kernel.Binding

theorem chunk9b2_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env9b1 (chunk9b2.map (·, true)) = .ok synthEnv :=
  checkDeclsSilentPreFrom_append_map chunk9b2a_ok chunk9b2b_ok

end Ix.Kernel.Binding
