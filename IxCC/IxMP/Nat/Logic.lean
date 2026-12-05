import IxMP.Nat.Basic

/-!
# Bitwise operations on naturals (`IxMP.Nat.Logic`)

`land`, `lor`, `xor` (Lean's `Nat.land`, `Nat.lor`, `Nat.xor`), limb by limb into a fresh array: `land`
over the common length, `lor` and `xor` over the longer operand (the longer one's limbs copied past
the shorter one's end). Loops of four parameters; each loaded limb is read by the next binding or
followed by another load. Proved in `IxMP.Nat.Proof.Logic`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- Push `a[i] &&& b[i]` while both have limb `i`. -/
def andLoop (dst a b : Array UInt64) (i : Nat) : Array UInt64 :=
  if hi : i < a.size then
    if hb : i < b.size then
      let x := a[i]
      let y := b[i]
      andLoop (dst.push (x &&& y)) a b (i + 1)
    else dst
  else dst
termination_by a.size - i

/-- Push `a[i] ||| b[i]` (a missing limb reading as `0`) while either has limb `i`. -/
def orLoop (dst a b : Array UInt64) (i : Nat) : Array UInt64 :=
  if hi : i < a.size then
    if hb : i < b.size then
      let x := a[i]
      let y := b[i]
      orLoop (dst.push (x ||| y)) a b (i + 1)
    else orLoop (dst.push a[i]) a b (i + 1)
  else if hb : i < b.size then orLoop (dst.push b[i]) a b (i + 1)
  else dst
termination_by max a.size b.size - i

/-- Push `a[i] ^^^ b[i]` (a missing limb reading as `0`) while either has limb `i`. -/
def xorLoop (dst a b : Array UInt64) (i : Nat) : Array UInt64 :=
  if hi : i < a.size then
    if hb : i < b.size then
      let x := a[i]
      let y := b[i]
      xorLoop (dst.push (x ^^^ y)) a b (i + 1)
    else xorLoop (dst.push a[i]) a b (i + 1)
  else if hb : i < b.size then xorLoop (dst.push b[i]) a b (i + 1)
  else dst
termination_by max a.size b.size - i

/-- **`Nat.land`**. -/
def land (x y : Natural) : Natural :=
  ofLimbs (andLoop (Array.emptyWithCapacity (min x.limbs.size y.limbs.size)) x.limbs y.limbs 0)

/-- **`Nat.lor`**. -/
def lor (x y : Natural) : Natural :=
  ofLimbs (orLoop (Array.emptyWithCapacity (max x.limbs.size y.limbs.size)) x.limbs y.limbs 0)

/-- **`Nat.xor`**. -/
def xor (x y : Natural) : Natural :=
  ofLimbs (xorLoop (Array.emptyWithCapacity (max x.limbs.size y.limbs.size)) x.limbs y.limbs 0)

end IxMP.Natural
