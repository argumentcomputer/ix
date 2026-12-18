module

public import IxCK.Kernel.Model.DeclWeakenRules
public import IxCK.Kernel.Semantics.DeclWeakenU

@[expose] public section

/-!
# Uniform-route declaration weakening specialized to `rulesJ`

`BlockRouteJ.weaken` and `DeclRunJ.weaken_indRoutesU` (`Semantics/DeclWeakenU.lean`) at the
derivation package `rulesJ`, which weakens along every `EnvExt` (`judgementsWeaken_rulesJ`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env ConstantInfo Declaration EnvExt basisPinHit)

variable {md : Mode}

theorem BlockRouteJ.weaken_rulesJU {env env₂ X : Env md} {block : List (ConstantInfo md)}
    {nP : Nat} (hx : EnvExt env X)
    (hfresh : IndBlockFresh X block nP) (hpf : BlockProjFnsFresh X block nP)
    (h : BlockRouteJ rulesJ env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      BlockRouteJ rulesJ X block nP ⟨added ++ X.consts⟩ :=
  Semantics.BlockRouteJ.weaken judgementsWeaken_rulesJ hx hfresh hpf h

theorem DeclRunJ.weaken_rulesJ_indRoutesU {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      BlockProjFnsFresh X block nP)
    (h : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ X) X d ⟨added ++ X.consts⟩ :=
  Semantics.DeclRunJ.weaken_indRoutesU judgementsWeaken_rulesJ hx hfresh hfreshInd hprojFns h

end Ix.Kernel.Model
