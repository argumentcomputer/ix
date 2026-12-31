import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.IxVMBridge.Final

set_option autoImplicit false

/-! # Compatibility bridge between `ProgramBridge.CircuitSoundOf` and `IxVM.Refinement.CircuitSound` -/

namespace Ix.Cert.ProgramBridge

open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest16)

/-- `IxVM.Refinement.CircuitSound` is the generic circuit statement of `IxVM_A.source` at
`verify_claim` on a digest argument. -/
theorem circuitSound_iff (P : List (Aiur.Generic.SourceSemantics.Call Fp) → Digest16 → Prop) :
    IxVM.Refinement.CircuitSound P ↔
      CircuitSoundOf IxVM_A.source IxVM_A.entry (fun d => [IxVM.Refinement.digestValue d]) P :=
  Iff.rfl

end Ix.Cert.ProgramBridge
