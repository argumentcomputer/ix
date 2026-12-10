import IxCCCorrect.GroundArrayLT
import IxCC.Exe.CertTrapFree

/-!
# Trap-free on a second kernel (`IxCCCorrect.TrapFreeB`)

`groundShapeCheckSrcATB k k'` grounds the source on the claim's kernel `k` and runs the trap-free
check on a second kernel `k'` (in production: the acceptance of the closure with the in-range
record added, `trapFreeKernel`). Both checks read the same `src`, `checked`, `ann`, `view`, shape
certificate and target, so the root is the same: the first root of `src`, at the target.
`groundShapeCheckSrcATB_sound` gives the claim's array grounding on `k` unchanged, and that root
never traps; every hypothesis of `groundShapeCheckSrcAT_noTrap` is discharged from `k'` alone,
and the statement holds for every `k'`, so nothing about how `k'` was built is assumed.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Program)

universe u

/-- **Soundness of the two-kernel trap-free check.** -/
theorem groundShapeCheckSrcATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckSrcATB k k' src checked ann view sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf src root →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundShapeCheckSrcATB at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckSrcAT_noTrap hT V⟩

end IxCC.Correct
