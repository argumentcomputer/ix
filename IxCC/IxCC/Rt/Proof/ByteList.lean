import IxCC.Fir.Semantics

/-! # Canonical Fir byte list (`IxCC.Rt.Proof.ByteList`)

Factored out of `Rt.Proof.LayList` so `Rt.Rc.Proof.LayListRc` does not pull in
the immortal-heap `LayList` / `Backend.Proof.Driver` chain. -/

set_option autoImplicit false

namespace IxCC.Rt.Proof

/-- Canonical Fir value of `List UInt8` over `nilInfo` and `consInfo`. -/
def firByteList (nilInfo consInfo : Fir.CtorInfo) : List UInt8 → Fir.Val
  | [] => .ctor nilInfo []
  | b :: bs => .ctor consInfo [.lit (.nat b.toNat), firByteList nilInfo consInfo bs]

end IxCC.Rt.Proof
