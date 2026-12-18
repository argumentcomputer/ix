module

public import IxCK.Kernel.Semantics.DeclWeaken
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJWeaken

@[expose] public section

/-!
# Declaration weakening over the uniform inductive route

`DeclRunJ.weaken` instantiated at the uniform installer's route `BlockRouteJ`, whose step
weakens by `BlockRouteJ.weaken` given the block's freshness in `X` (`IndBlockFresh`) and the
freshness of its structures' projection functions (`BlockProjFnsFresh`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env ConstantInfo Declaration EnvExt basisPinHit)

variable {md : Mode}

/-- Declaration-step weakening specialized to the uniform inductive route (`BlockRouteJ`). -/
theorem DeclRunJ.weaken_indRoutesU {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      BlockProjFnsFresh X block nP)
    (h : DeclRunJ J (BlockRouteJ J env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ J (BlockRouteJ J X) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken hJ hx hfresh (fun hd hpin hind =>
    Or.inr (BlockRouteJ.weaken hJ hx (hfreshInd _ _ hd hpin) (hprojFns _ _ hd hpin) hind)) h

end Ix.Kernel.Semantics
