import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Mul
import IxMP.Nat.Decimal
import IxMP.Nat.DivLimb
import IxMP.Nat.Bits
import IxMP.Nat.Logic
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Mul
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.DivLimb
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.Logic

/-!
# IxMP's operations on naturals (`IxMP.Nat`)

`IxMP.Natural` (a canonical limb array) and its operations, each proved by an equation on `toNat` with
no side condition: `add`, `sub` (truncating), `mul` (schoolbook), `cmp`, `beq`, `blt`, `ble`, the
in-place `addIn`, `subIn`, and decimal printing `toDecimal` (equal to `Nat.repr`).
-/
