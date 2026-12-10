import IxCC.Xv.Syntax

/-! Allocation certificate types referenced by `Recheck.Cert`. -/
namespace IxCC.Xv.Alloc

open IxCC.Lir (VReg)

/-- An inserted copy; never from one stack cell to another. -/
inductive Edit where
  | move (dst src : Loc)
  deriving DecidableEq, Repr, Inhabited

structure BlockOut where
  locs : List (List Loc) := []
  termLocs : List Loc := []
  edits : List (Nat × Edit) := []
  cert : List (Loc × List VReg) := []
  deriving DecidableEq, Repr, Inhabited

/-- The allocation of one function. -/
structure Output where
  /-- One entry per block, in label order. -/
  blocks : List BlockOut
  /-- Frame slots `0 … numSlots − 1`. -/
  numSlots : Nat
  deriving DecidableEq, Repr, Inhabited

end IxCC.Xv.Alloc
