module

public import IxCK.Kernel.Model.Inductives.BlockRecData

public section

/-!
# The equation list's LEVEL-PARAMETER invariance

`heqP` — the equation list reads alike at two level valuations that
agree on a recursor's own `levelParams` — needs each of its six
components ψ-congruent there.  This file has the recursors' pinned
level parameters, the congruence of `pdoms`, and the equation list's
congruence in its components.  The opened residue `Rb0` carries `fvar`
openers, whose type annotations `denoteMeta` never reads; its
congruence goes through `lpDefF` (`Model/Annot/LpDefF.lean`), the
`allLevelParamsDefined` footprint with `fvar` types ignored. -/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo)

variable {V : Type w} [SetTheory V] {μ : CheckMode}


/-! ## The six components, ψ-congruent at a recursor's parameters -/

section Components

open Ix.Kernel (BlockParts)

variable {envC : (Env md)} {p : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {F : Nat}

/-- **`pdoms`** — the recursor type's binder data, off its reading
(`recStage_tyPis`), which is ψ-congruent at any recursor's
parameters (`blockRecTyAV_params_ext`). -/
theorem blockRulePdomsAV_params_ops {O : RulesOps md} (mpC : EnvModelM V μ envC)
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG O.ops envC p cvTas ctorsAs rs memR)
    {i : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[i]? = some r) {ψ₁ ψ₂ : LevelParam → Nat} (hq : ∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q)
    {c : Nat} (hc : c < rs.length) :
    blockRulePdomsAV mpC.base2.acval envC p.toBlockShape rs ψ₁ c
      = blockRulePdomsAV mpC.base2.acval envC p.toBlockShape rs ψ₂ c := by
  have hrc : rs[c]? = some rs[c] := List.getElem?_eq_getElem hc
  obtain ⟨-, -, -, -, hM₁, hN₁, -⟩ := recStage_tyPis_ops mpC h hrc ψ₁
  obtain ⟨-, -, -, -, hM₂, hN₂, -⟩ := recStage_tyPis_ops mpC h hrc ψ₂
  have hT := blockRecTyAV_params_ext_ops mpC h hr hq hc
  have hs₁ := stripPisAV_mkPisAV (blockRecRdsAV mpC.base2.acval envC p.toBlockShape rs ψ₁ c)
    (blockRecConclAV mpC.base2.acval envC p.toBlockShape rs ψ₁ c)
  have hs₂ := stripPisAV_mkPisAV (blockRecRdsAV mpC.base2.acval envC p.toBlockShape rs ψ₂ c)
    (blockRecConclAV mpC.base2.acval envC p.toBlockShape rs ψ₂ c)
  rw [← hM₁, hT, hM₂, hN₁, ← hN₂, hs₂] at hs₁
  have hR : blockRecRdsAV mpC.base2.acval envC p.toBlockShape rs ψ₂ c
      = blockRecRdsAV mpC.base2.acval envC p.toBlockShape rs ψ₁ c :=
    congrArg Prod.fst (Option.some.inj hs₁)
  simp only [blockRulePdomsAV, hR]

theorem blockRulePdomsAV_params (hμ : μ.verifiedChecks = true) (mpC : EnvModelM V μ envC)
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC p cvTas ctorsAs rs memR)
    {i : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[i]? = some r) {ψ₁ ψ₂ : LevelParam → Nat} (hq : ∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q)
    {c : Nat} (hc : c < rs.length) :
    blockRulePdomsAV mpC.base2.acval envC p.toBlockShape rs ψ₁ c
      = blockRulePdomsAV mpC.base2.acval envC p.toBlockShape rs ψ₂ c := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact blockRulePdomsAV_params_ops (O := runOps F) mpC h hr hq hc

/-- **The equation list is congruent in its six components** below
`K` and the rule counts. -/
theorem blockIotaEqsAV_congr {K : Nat} {nCt : Nat → Nat}
    {pdoms pdoms' : Nat → List AnnotTerm} {fdoms fdoms' es es' ihs ihs' : Nat → Nat → List AnnotTerm}
    {mk mk' Rb Rb' : Nat → Nat → AnnotTerm}
    (hp : ∀ c, c < K → pdoms c = pdoms' c)
    (hrest : ∀ c, c < K → ∀ j, j < nCt c →
      fdoms c j = fdoms' c j ∧ es c j = es' c j ∧ ihs c j = ihs' c j ∧ mk c j = mk' c j ∧
        Rb c j = Rb' c j) :
    blockIotaEqsAV K nCt pdoms fdoms es ihs mk Rb
      = blockIotaEqsAV K nCt pdoms' fdoms' es' ihs' mk' Rb' := by
  rw [blockIotaEqsAV, blockIotaEqsAV]
  show (List.range K).flatMap _ = (List.range K).flatMap _
  rw [List.flatMap, List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
  have hcK := List.mem_range.mp hc
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hrest c hcK j (List.mem_range.mp hj)
  simp only [hp c hcK, h1, h2, h3, h4, h5]

end Components

end Ix.Kernel.Model
