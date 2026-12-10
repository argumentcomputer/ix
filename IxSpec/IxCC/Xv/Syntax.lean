import IxCC.Lir.Syntax
import IxCC.X86.Types

/-! Xl location type referenced by `Recheck.Cert`. -/
namespace IxCC.Xv

/-- An Xl location. `slot i` is the `i`-th cell of the frame; `inArg i` and
`outArg i` are the incoming and outgoing stack-argument cells (8 bytes
each) past the convention's seven argument registers. -/
inductive Loc where
  | reg (r : X86.GPR)
  | slot (i : Nat)
  | inArg (i : Nat)
  | outArg (i : Nat)
  deriving DecidableEq, Repr, Inhabited

end IxCC.Xv
