module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
public import IxCK.Kernel.Model.PartitionCoherenceBase

@[expose] public section

/-!
# The uniform installer's route along a package homomorphism

`BlockRouteJ.mapJ`: the route over `J₁` is the route over every package `J₁` maps into
(`JudgementsHom`). The run's operations are kept; only their judgement record is moved.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env ConstantInfo BlockParts)

variable {md : Mode} {J₁ J₂ : Judgements md}

theorem DeclBlockRunJ.mapJ (hH : JudgementsHom J₁ J₂) {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : DeclBlockRunJ J₁ env block p₀ env₂) : DeclBlockRunJ J₂ env block p₀ env₂ :=
  h.mono (fun _ _ _ _ hr => hH.annot hr) (fun _ _ _ _ hr => hH.infer hr)
    (fun _ _ _ _ hr => hH.defeq hr) (fun _ _ _ _ hr => hH.sort hr)
    (fun _ _ _ _ hr => hH.whnf hr)

theorem BlockRouteJ.mapJ (hH : JudgementsHom J₁ J₂) {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (h : BlockRouteJ J₁ env block nP env₂) : BlockRouteJ J₂ env block nP env₂ := by
  obtain ⟨p₀, hp, hR⟩ := h
  exact ⟨p₀, hp, hR.mapJ hH⟩

end Ix.Kernel.Semantics
