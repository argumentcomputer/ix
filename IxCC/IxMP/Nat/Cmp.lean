import IxMP.Nat.Basic
import IxMP.Mpn.Cmp

/-!
# Comparison of naturals (`IxMP.Nat.Cmp`)

`cmpLimbs a b` on canonical arrays: by size, and for equal sizes by `IxMP.Mpn.cmpN` from the top limb.
`Natural.cmp`, `beq`, `blt`, `ble`. Proved in `IxMP.Nat.Proof.Cmp`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- **Compare two canonical limb arrays.** -/
def cmpLimbs (a b : Array UInt64) : Ordering :=
  if h1 : a.size < b.size then .lt
  else if h2 : b.size < a.size then .gt
  else Mpn.cmpN a 0 b 0 a.size (by omega) (by omega)

/-- **Comparison.** -/
def cmp (x y : Natural) : Ordering := cmpLimbs x.limbs y.limbs

/-- Equality test. -/
def beq (x y : Natural) : Bool :=
  match cmp x y with
  | .eq => true
  | _ => false

/-- `<` test. -/
def blt (x y : Natural) : Bool :=
  match cmp x y with
  | .lt => true
  | _ => false

/-- `≤` test. -/
def ble (x y : Natural) : Bool :=
  match cmp x y with
  | .gt => false
  | _ => true

end IxMP.Natural
