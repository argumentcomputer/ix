import IxMP.Nat.Basic
import IxMP.Nat.Small
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Mul
import IxMP.Nat.MulFast
import IxMP.Nat.Decimal
import IxMP.Nat.DivLimb
import IxMP.Nat.DivSmall
import IxMP.Nat.Bits
import IxMP.Nat.Logic
import IxMP.Nat.Div
import IxMP.Nat.Lehmer
import IxMP.Nat.Gcd
import IxMP.Nat.Pow
import IxMP.Nat.Proof.Small
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Mul
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.DivLimb
import IxMP.Nat.Proof.DivSmall
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.Logic
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.Div22
import IxMP.Nat.Proof.Lehmer
import IxMP.Nat.Proof.Gcd
import IxMP.Nat.Proof.Pow

/-!
# IxMP's operations on naturals (`IxMP.Nat`)

`IxMP.Natural` (a canonical limb array) and its operations, each proved by an equation on `toNat` with
no side condition: `add`, `sub` (truncating), `mul` (Karatsuba / Toom-3 / schoolbook), `cmp`, `beq`, `blt`, `ble`, the
in-place `addIn`, `subIn`, decimal printing `toDecimal` (equal to `Nat.repr`), division by a limb
(`divLimb`, `modLimb`), shifts, `land`, `lor`, `xor`, `pred`, `log2`, `ofNat`, division with remainder
(`div`, `mod`, stated through `IxMP.Spec.DivModOk`), `gcd` (Lehmer's method with a result check) and `pow`.
-/
