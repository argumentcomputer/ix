module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Verify.Cached.KnotExt.WhnfCore
public import IxCK.Kernel.Verify.Cached.KnotExt.Infer
public import IxCK.Kernel.Verify.Cached.KnotExt.Defeq
public import IxCK.Kernel.Verify.Cached.KnotExt.Annot

public section

/-!
# Closed-extension invariance of `coreKnotI`

Ties together the five parallel-proved modules (`Defs`, `WhnfCore`, `Infer`,
`Defeq`, `Annot`) into the capstone fuel-induction theorem `coreKnotI_ext`:
for any closed extension `ClosedExt fe₁ fe₂` and any `fe₁`-closed input term,
`coreKnotI mode fe₁ F` and `coreKnotI mode fe₂ F` compute the exact same result
and cache state, and preserve `constsResolveFP fe₁` and `StateClosed fe₁`.
-/

namespace Ix.Kernel.Cached

/-- **Closed-extension invariance of `coreKnotI`**, proved by induction on fuel `F`. -/
theorem coreKnotI_ext {md : Mode} {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) : ∀ F, KnotExtAt mode fe₁ fe₂ F
  | 0 => KnotExtAt.zero mode fe₁ fe₂
  | F + 1 =>
    let ih := coreKnotI_ext hExt F
    coreKnotI_step hExt ih
      (fun _ _ _ _ he hs => whnfCoreBodyI_ext hExt ih he hs)
      (fun _ _ _ he hs => whnfBodyI_ext hExt ih he hs)
      (fun _ _ _ he hs => inferBodyI_ext hExt ih he hs)
      (fun _ _ _ he hs => inferBodyIOI_ext hExt ih he hs)
      (fun _ _ _ _ ha hb hs =>
        defeqBodyI_ext hExt ih
          (fun _ _ _ he hs => reduceNatI_ext hExt ih he hs)
          (fun _ _ _ _ _ hsn hc hs => reduceProjCoreI_ext hExt ih hsn hc hs)
          (fun _ _ _ _ ha' hb' hs => stuckIrrelI_ext hExt ih ha' hb' hs)
          (fun _ _ _ _ _ _ hty hbd hb' hs => etaCertI_ext ih hty hbd hb' hs)
          (fun _ _ _ _ ha' hb' hs => defEqAppArgsI_ext ih ha' hb' hs)
          ha hb hs)
      (fun _ _ _ he hs => annotateBodyI_ext hExt ih he hs)

end Ix.Kernel.Cached
