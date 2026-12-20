module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplay
public import IxCK.Kernel.Model.PartitionCoherenceBase

@[expose] public section

/-!
# Replay along the coherence equivalence

Environments that agree up to theorem values and projection-table guards (`EnvCohEquiv`)
simulate each other's lookups (`FindSim.of_cohEquiv`) and move the theorem-blind package's
relations (`judgementsMove_rulesJND`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env ConstantInfo)

variable {md : Mode}

theorem presenceOnly_eq_isThmOrProj (c : ConstantInfo md) :
    c.presenceOnly = c.isThmOrProj := by
  cases c <;> rfl

theorem FindSim.of_cohEquiv {E E' : Env md} (h : EnvCohEquiv E E') :
    FindSim E.find? E'.find? where
  exact := fun hk hp => h.find?_nonThmProj_mp hk (by rw [← presenceOnly_eq_isThmOrProj]; exact hp)
  presence := fun {k} {c} hk hp => by
    rcases h.find_cases k with ⟨h1, -⟩ | ⟨cv, v₁, v₂, h1, h2⟩ | ⟨t₁, t₂, h1, h2, -⟩ | ⟨c₁, h1, h2⟩
    · rw [h1] at hk; exact nomatch hk
    · exact ⟨_, h2, rfl⟩
    · exact ⟨_, h2, rfl⟩
    · rw [h1] at hk
      obtain rfl := Option.some.inj hk
      exact ⟨c₁, h2, hp⟩

theorem judgementsMove_rulesJND {E₀ E : Env md} (h : EnvCohEquiv E₀ E) :
    JudgementsMove rulesJND E₀ E :=
  ⟨fun hr => hr, fun hr => rulesJND_infer_of_cohEquiv h hr,
    fun hr => rulesJND_defeq_of_cohEquiv h hr, fun hr => rulesJND_sort_of_cohEquiv h hr,
    fun hr => redND_of_cohEquiv h hr⟩

end Ix.Kernel.Semantics
