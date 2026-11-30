import IxCC.Rt.BigNat.Dispatch
import IxCC.Link.NatLib

/-! # The slow-path table a lowering takes (`IxCC.Link.Slow`)

The interface of `notes/nat-link.md` ("Interface: slow path"): in the program linked at `Fir`
(`linkFir P U`), the slow path of `Nat` primitive `op` is the function `P.size + U.entry op`
(`slowFn`), and the number is the same at `Cfg.Rc` and `Lir`. `slowProcs` packs the sixteen into
the existing `Rt.BigNat.BigNatProcs` (`Rt/BigNat/Dispatch.lean`); it is `none` unless the unit has
an entry for every one. -/

set_option autoImplicit false

namespace IxCC.Link

/-- The sixteen slow-path functions of the linked program, `base` the program's own function count. -/
def slowProcs (base : Nat) (L : NatLib) : Option Rt.BigNat.BigNatProcs := do
  let f := slowFn base L
  return {
    add := ← f .natAdd, sub := ← f .natSub, pred := ← f .natPred, mul := ← f .natMul
    div := ← f .natDiv, mod := ← f .natMod, pow := ← f .natPow, gcd := ← f .natGcd
    beq := ← f .natBeq, ble := ← f .natBle, blt := ← f .natBlt, land := ← f .natLand
    lor := ← f .natLor, xor := ← f .natXor, shl := ← f .natShl, shr := ← f .natShr }

end IxCC.Link
