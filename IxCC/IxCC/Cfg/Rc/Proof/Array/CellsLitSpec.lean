import IxCC.Cfg.Rc.Proof.Array.CellsLit
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce

/-! # The big literal's code meets `NatLitSpec` (`IxCC.Cfg.Rc.Proof.Array.Cells`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt
open IxCC.Rt.Rc.Array

/-- With the packed 64-bit array procedures in the program, the code of a big literal that
allocates through their `alloc` satisfies `NatLitSpec`. -/
theorem natLitSpec_of_fns {lp : Lir.Program} {t : Ops.Fns} (hf : FnsOk lp t (.packed .w64))
    (ok : Own.Body → Prop) : NatLitSpec lp t.alloc ok :=
  fun hF hH hrun hC hl ho hn inv => natLitCells_spec hf hF hH hrun hC hl ho hn inv

end IxCC.Cfg.Rc.Proof.Array.Cells
