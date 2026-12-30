import IxCK.Kernel.Binding.Witness.Chunks3a
import IxCK.Kernel.Binding.Witness.Chunks3b
import IxCK.Kernel.Binding.Witness.Chunks3c

namespace Ix.Kernel.Binding

theorem chunk7_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env6b (chunk7.map (·, true)) = .ok env7 :=
  checkDeclsSilentPreFrom_append_map chunk7a_ok chunk7b_ok

end Ix.Kernel.Binding
