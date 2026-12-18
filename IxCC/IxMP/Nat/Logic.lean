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

/-- Push `a[i] ||| b[i]` (a missing limb reading as `0`) for `i < n`. -/
def orLoopN (dst a b : Array UInt64) (i n : Nat) : Array UInt64 :=
  if _hn : i < n then
    if hi : i < a.size then
      if hb : i < b.size then
        let x := a[i]
        let y := b[i]
        orLoopN (dst.push (x ||| y)) a b (i + 1) n
      else orLoopN (dst.push a[i]) a b (i + 1) n
    else if hb : i < b.size then orLoopN (dst.push b[i]) a b (i + 1) n
    else dst
  else dst
termination_by n - i

/-- Push `a[i] ||| b[i]` (a missing limb reading as `0`) while either has limb `i`. -/
def orLoop (dst a b : Array UInt64) (i : Nat) : Array UInt64 :=
  orLoopN dst a b i (max a.size b.size)

/-- Push `a[i] ^^^ b[i]` (a missing limb reading as `0`) for `i < n`. -/
def xorLoopN (dst a b : Array UInt64) (i n : Nat) : Array UInt64 :=
  if _hn : i < n then
    if hi : i < a.size then
      if hb : i < b.size then
        let x := a[i]
        let y := b[i]
        xorLoopN (dst.push (x ^^^ y)) a b (i + 1) n
      else xorLoopN (dst.push a[i]) a b (i + 1) n
    else if hb : i < b.size then xorLoopN (dst.push b[i]) a b (i + 1) n
    else dst
  else dst
termination_by n - i

/-- Push `a[i] ^^^ b[i]` (a missing limb reading as `0`) while either has limb `i`. -/
def xorLoop (dst a b : Array UInt64) (i : Nat) : Array UInt64 :=
  xorLoopN dst a b i (max a.size b.size)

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
