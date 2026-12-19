import IxMP.Bridge.X86
import IxMP.Bridge.Prim
import IxMP.Bridge.LimbOps

/-!
# Bridges from the compiler's existing readings to IxMP's (`IxMP.Bridge`)

* `IxMP.Bridge.X86`: `IxCC.NatRep` and `IxCC.BigNat` read limbs as `IxMP.Spec.natOfLimbs` does.
* `IxMP.Bridge.Prim`: the operation table agrees with the compiler's `Nat` primitives.
* `IxMP.Bridge.LimbOps`: `IxMP.Word` agrees with `IxCC.BigNat.LimbOps` and with the compiler's
  limb-component operations.

The circuit readings (Aiur, IxVM) are bridged in `IxCCAiur`, which sees both sides
(`notes/spec.md` on the IxMP swarm, "Bridges for a later lane").
-/
