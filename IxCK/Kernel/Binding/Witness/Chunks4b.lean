import IxCK.Kernel.Binding.Witness.Chunks4b1
import IxCK.Kernel.Binding.Witness.Chunks4b2

namespace Ix.Kernel.Binding

theorem chunk9a_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env8 (chunk9a.map (·, true)) = .ok env9a :=
  checkDeclsSilentPreFrom_append_map chunk9a1_ok chunk9a2_ok

end Ix.Kernel.Binding
