import IxCC.Cfg.Rc.Markers

set_option autoImplicit false
namespace IxCC.Cfg.Rc

/-- **The raw 64-bit word layout** of a program on the reference-counted route: the registers
each function holds as untagged 64-bit words, and the functions whose result is one. No
lowering reads it: the plain-RC lowering reads `Cfg.Rc.Raw.ArrLayout`, and the replays check
the candidate `Cfg.Rc.generate` makes, whose layout is empty. -/
structure RawLayout where
  vars : Src.NatMap (List Nat) := .leaf
  rets : List Nat := []
  deriving Inhabited

namespace RawLayout

def isRaw (L : RawLayout) (f x : Nat) : Bool := (L.vars.getD f []).contains x

def retRaw (L : RawLayout) (f : Nat) : Bool := L.rets.contains f

end RawLayout

structure Program where
  base : Cfg.Program
  actions : Src.NatMap ActionTable
  raw : RawLayout := {}

end IxCC.Cfg.Rc
