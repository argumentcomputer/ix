import IxCK.Kernel.Audit.NativeCapstones

/-!
# Non-vacuity selftest witness for `nativeABI_strongModel` (`NativeSelfTest`)
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

namespace Ix.Kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Positive Lean-side non-vacuity witness for `nativeABI_strongModel`: the genuine
`mode = 2` polymorphic identity chunk (`cfSelfTestChunk 1`, 208 bytes) satisfies
`hload ∧ hchk ∧ hpass` by kernel reduction (zero `native_decide`). -/
theorem nativeABI_strongModel_selftest_witness (V : Type w) [SetTheory V] :
    let env := nativeLoadChunks (nativeEnvEmpty 16) [(cfSelfTestChunk 1, 208)]
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  exact nativeABI_strongModel V (capHint := 16) (fuel := 100000)
    (chunks := [(cfSelfTestChunk 1, 208)])
    (by decide) rfl (by decide) (by decide)

end Ix.Kernel

end Ix.Kernel.Cached
