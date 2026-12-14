import IxCC.Cfg.Rc.Proof.Array.CellsReleaseStatics
import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec

/-! # A release keeps the static `Nat` cells (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The two statements the reference-count steps take as premises hold. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

/-- A return of the recursive release keeps the static `Nat` cells. -/
theorem decArrKeepsStatics_holds : DecArrKeepsStatics := decArr_keeps_statics_body

/-- A return of the leaf release keeps the static `Nat` cells and their slots. -/
theorem freeLeafKeepsStatics_holds : FreeLeafKeepsStatics := freeLeaf_keeps_statics

end IxCC.Cfg.Rc.Proof.Array.Cells
