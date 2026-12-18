module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJWeaken
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJCongrKit

@[expose] public section

/-!
# The uniform installer's route along the coherence equivalence

Over the theorem-blind package, a run of the uniform installer at `env₁` replays at any
`env₂` agreeing with it up to theorem values and projection-table guards, installing the same
entries.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env ConstantInfo)

variable {md : Mode}

theorem BlockRouteJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {block : List (ConstantInfo md)} {nP : Nat}
    (h : BlockRouteJ rulesJND env₁ block nP env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      BlockRouteJ rulesJND env₂ block nP ⟨added ++ env₂.consts⟩ := by
  obtain ⟨p₀, hp, hR⟩ := h
  have hnone : ∀ n, env₁.find? n = none → env₂.find? n = none :=
    fun n hn => (heq.find?_eq_none_iff n).mp hn
  obtain ⟨added, h1, h2⟩ := declBlockRunJ_replay (R := EnvCohEquiv)
    (fun hr => judgementsMove_rulesJND hr) (fun added _ => heq.append_same added)
    (FindSim.of_cohEquiv heq) (fun _ _ => hnone _) (fun _ _ _ => hnone _)
    (fun _ _ _ _ _ _ _ => hnone _) hp hR
  exact ⟨added, h1, p₀, hp, h2⟩

end Ix.Kernel.Semantics
