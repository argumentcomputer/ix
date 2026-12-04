import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp

/-!
# IxMP's operations on naturals (`IxMP.Nat`)

`IxMP.Natural` (a canonical limb array) and its operations, each proved by an equation on `toNat` with
no side condition: `add`, `sub` (truncating), `cmp`, `beq`, `blt`, `ble`.
-/
