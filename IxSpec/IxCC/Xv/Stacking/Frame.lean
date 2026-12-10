import IxCC.X86.Types

/-! Frame-layout certificate type referenced by `Recheck.Cert`. -/
namespace IxCC.Xv.Stacking

/-- A frame layout. Offsets are from `rsp` after the prologue. -/
structure FrameLayout where
  /-- Bytes from `rsp` to the return address (`sub rsp, size`); 0 is frameless. -/
  size : Nat
  /-- The cell of each Xl slot, by slot index. -/
  slotOff : List Nat
  /-- The cell of each saved callee-saved register. -/
  saveOff : List (X86.GPR × Nat)
  /-- Outgoing-argument cells at `[rsp, rsp + 8·outArgs)`. -/
  outArgs : Nat
  deriving DecidableEq, Repr, Inhabited

end IxCC.Xv.Stacking
