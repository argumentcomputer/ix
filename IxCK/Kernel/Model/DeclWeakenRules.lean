module

public import IxCK.Kernel.Semantics.DeclWeaken
public import IxCK.Kernel.Model.JudgeRules
import IxCK.Kernel.Rules.Transport

@[expose] public section

/-!
# Declaration weakening specialized to `rulesJ`

Instantiates `JudgementsWeaken` (`Semantics/DeclWeaken.lean`) at the derivation package
`rulesJ` (`Model/JudgeRules.lean`), using `Infer.weaken`, `DefEq.weaken`, and `Red.weaken`
(`Rules/Transport.lean`), and exports direct `rulesJ` specializations for every declaration
record (`ConstantValRunJ`, `ValueFrontRunJ`, `DeclThmRunJ`, `DeclOpaqueRunJ`,
`DeclDefnRunJ`, `DeclAxiomRunJ`, `DeclIndRunJ`, `DeclNativeRunJ`, `DeclNativeNoRecRunJ`,
`DeclRecTwinRunJ`, `IndRoutesJ`, and `DeclRunJ`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel.Rules

/-- The derivation package `rulesJ` weakens along every `EnvExt`. -/
theorem judgementsWeaken_rulesJ {md : Ix.Kernel.Mode} : JudgementsWeaken (rulesJ (md := md)) where
  annot := fun _ h => h
  infer := fun hx h => Infer.weaken hx h
  defeq := fun hx h => DefEq.weaken hx h
  sort := fun hx h => Red.weaken hx h
  whnf := fun hx h => Red.weaken hx h

end Ix.Kernel.Model

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key ConstantVal ConstantInfo NativeParts ReducibilityHint
  Declaration EnvExt projTableName projFnName auxKey propextName choiceName basisPinHit)
open Ix.Kernel.Model (rulesJ judgementsWeaken_rulesJ)

theorem ConstantValRunJ.weaken_rulesJ {env X : Env md} {cv : ConstantVal md} {type' : Expr md}
    (hx : EnvExt env X) (hf : (X.find? cv.name).isNone = true)
    (h : ConstantValRunJ rulesJ env cv type') :
    ConstantValRunJ rulesJ X cv type' :=
  ConstantValRunJ.weaken judgementsWeaken_rulesJ hx hf h

theorem ValueFrontRunJ.weaken_rulesJ {env X : Env md} {cv : ConstantVal md}
    {value type' value' : Expr md}
    (hx : EnvExt env X) (h : ValueFrontRunJ rulesJ env cv value type' value') :
    ValueFrontRunJ rulesJ X cv value type' value' :=
  ValueFrontRunJ.weaken judgementsWeaken_rulesJ hx h

theorem DeclThmRunJ.weaken_rulesJ {env env₂ X : Env md} {cv : ConstantVal md} {value : Expr md}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclThmRunJ rulesJ env cv value env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclThmRunJ rulesJ X cv value ⟨added ++ X.consts⟩ :=
  DeclThmRunJ.weaken judgementsWeaken_rulesJ hx hf h

theorem DeclOpaqueRunJ.weaken_rulesJ {env env₂ X : Env md} {cv : ConstantVal md}
    {value : Expr md} (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclOpaqueRunJ rulesJ env cv value env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclOpaqueRunJ rulesJ X cv value ⟨added ++ X.consts⟩ :=
  DeclOpaqueRunJ.weaken judgementsWeaken_rulesJ hx hf h

theorem DeclDefnRunJ.weaken_rulesJ {env env₂ X : Env md} {cv : ConstantVal md}
    {value : Expr md} {hint : ReducibilityHint}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclDefnRunJ rulesJ env cv value hint env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclDefnRunJ rulesJ X cv value hint ⟨added ++ X.consts⟩ :=
  DeclDefnRunJ.weaken judgementsWeaken_rulesJ hx hf h

theorem DeclAxiomRunJ.weaken_rulesJ {env env₂ X : Env md} {cv : ConstantVal md}
    (hx : EnvExt env X)
    (hf : cv.name = propextName ∨ cv.name = choiceName → X.find? cv.name = none)
    (h : DeclAxiomRunJ rulesJ env cv env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclAxiomRunJ rulesJ X cv ⟨added ++ X.consts⟩ :=
  DeclAxiomRunJ.weaken judgementsWeaken_rulesJ hx hf h

theorem DeclIndRunJ.weaken_rulesJ {env env₂ X : Env md} {block : List (ConstantInfo md)}
    (hx : EnvExt env X) (hct : CtorTypesResolve env)
    (hfresh : ∀ ci ∈ block, X.find? ci.name = none)
    (hpt : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
      X.find? (projTableName ci.name) = none)
    (h : DeclIndRunJ rulesJ env block env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclIndRunJ rulesJ X block ⟨added ++ X.consts⟩ :=
  DeclIndRunJ.weaken judgementsWeaken_rulesJ hx hct hfresh hpt h

theorem DeclNativeRunJ.weaken_rulesJ {env env₂ X : Env md} {p₀ : NativeParts md}
    (hx : EnvExt env X)
    (hfT : X.find? p₀.cvT.name = none)
    (hfC : ∀ c ∈ p₀.ctors, X.find? c.1.name = none)
    (hfR : X.find? p₀.cvR.name = none)
    (hfTbl : X.find? (projTableName p₀.cvT.name) = none)
    (hfProj : p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
      X.find? (projFnName p₀.cvT.name j) = none)
    (h : DeclNativeRunJ rulesJ env p₀ env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclNativeRunJ rulesJ X p₀ ⟨added ++ X.consts⟩ :=
  DeclNativeRunJ.weaken judgementsWeaken_rulesJ hx hfT hfC hfR hfTbl hfProj h

theorem DeclNativeNoRecRunJ.weaken_rulesJ {env env₂ X : Env md} {p₀ : NativeParts md}
    (hx : EnvExt env X)
    (hfT : X.find? p₀.cvT.name = none)
    (hfC : ∀ c ∈ p₀.ctors, X.find? c.1.name = none)
    (hfTbl : X.find? (projTableName p₀.cvT.name) = none)
    (hfProj : p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
      X.find? (projFnName p₀.cvT.name j) = none)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclNativeNoRecRunJ rulesJ X p₀ ⟨added ++ X.consts⟩ :=
  DeclNativeNoRecRunJ.weaken judgementsWeaken_rulesJ hx hfT hfC hfTbl hfProj h

theorem DeclRecTwinRunJ.weaken_rulesJ {env env₂ X : Env md} {block : List (ConstantInfo md)}
    (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfreshRec : ∀ ci ∈ block, X.find? ci.name = none)
    (hfreshModel : ∀ ci ∈ block, X.find? (auxKey ci.name .model) = none)
    (h : DeclRecTwinRunJ rulesJ env block env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclRecTwinRunJ rulesJ X block ⟨added ++ X.consts⟩ :=
  DeclRecTwinRunJ.weaken judgementsWeaken_rulesJ hx hcompat hfreshRec hfreshModel h

theorem IndRoutesJ.weaken_rulesJ {env env₂ X : Env md} {block : List (ConstantInfo md)}
    {nP : Nat} (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfresh : IndBlockFresh X block nP)
    (h : IndRoutesJ rulesJ env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      IndRoutesJ rulesJ X block nP ⟨added ++ X.consts⟩ :=
  IndRoutesJ.weaken judgementsWeaken_rulesJ hx hcompat hfresh h

theorem DeclRunJ.weaken_rulesJ
    {Ind Ind' : List (ConstantInfo md) → Nat → Env md → Prop}
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X)
    (hfresh : DeclFresh X d)
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat},
      d = .indDecl block nP → basisPinHit block = none →
      Ind block nP env₂ →
      env₂ = env ∨ ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ Ind' block nP ⟨added ++ X.consts⟩)
    (h : DeclRunJ rulesJ Ind env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJ Ind' X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken judgementsWeaken_rulesJ hx hfresh hind h

theorem DeclRunJ.weaken_rulesJ_modeled {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X) (hct : CtorTypesResolve env)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      (∀ ci ∈ block, X.find? ci.name = none) ∧
      (∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
        X.find? (projTableName ci.name) = none))
    (h : DeclRunJ rulesJ (fun block _ => DeclIndRunJ rulesJ env block) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJ (fun block _ => DeclIndRunJ rulesJ X block) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken_modeled judgementsWeaken_rulesJ hx hct hfresh hfreshInd h

theorem DeclRunJ.weaken_rulesJ_indRoutes {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (h : DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJ (IndRoutesJ rulesJ X) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken_indRoutes judgementsWeaken_rulesJ hx hcompat hfresh hfreshInd h

end Ix.Kernel.Semantics
