module

public import IxCK.Kernel.Verify.BridgeWfImp
public import IxCK.Kernel.Verify.ExceptBind
public import IxCK.Kernel.Verify.Inductives.StructWF
public import IxCK.Kernel.Verify.Inductives.StructInv
public import IxCK.Kernel.Verify.Inductives.StructPartsInv
public import IxCK.Kernel.Verify.Inductives.SumInv
public import IxCK.Kernel.Verify.Inductives.SumWF
import IxCK.Kernel.Verify.FastOps
import IxCK.Kernel.Inductives.SumInstall

public section

/-!
# The per-member stage runs of the block install, inverted

The stages the block install runs per member (`checkSumTele`, `checkSumCtors`, the
field-sort and domain walks, the projection table), inverted to their records, and
environment well-formedness across their conses. The inversions themselves are the direct
install's (`StructWF`, `StructInv`, `StructPartsInv`, `SumInv`, `SumWF`): this module
re-exports them under one name and adds the throw refutation the block-level inversions use.
-/

namespace Ix.Kernel

/-- A thrown step never succeeds. -/
theorem structThrow_ne_ok {α : Type} {e : CheckError md} {a : α}
    (h : (throw e : CheckM md α) = .ok a) : False := by
  simp [throw, throwThe, MonadExceptOf.throw] at h

end Ix.Kernel
