import IxCK.Kernel.Binding.Witness.Chunks4a1
import IxCK.Kernel.Binding.Witness.Chunks4a2

namespace Ix.Kernel.Binding

theorem chunk8_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env7 (chunk8.map (·, true)) = .ok env8 :=
  checkDeclsSilentPreFrom_append_map chunk8a_ok chunk8b_ok

end Ix.Kernel.Binding
