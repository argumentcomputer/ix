import IxCCGrounding.Runs
import IxCC.Ground.StrictCheck

/-!
# The run terms run strictly (`IxCCGrounding.StrictRuns`)

`runs_of_sites` at strict: where the strict check holds at every constant of `S`
(`strictLetsB`, `strictLetsOk_of_check`), every run term SrcEval unfolds has a `RunsS true`
derivation, which is what `noTrap_term` and `noTrap_const` (`IxCCGrounding.NoTrap`) read.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- The strict check gives what `runs_of_corrS` asks at strict. -/
theorem strictLetsOk_of_check {p : Program} {κ : CId → KKey} {c : CId} {t : Term} {e : KExpr}
    (h : strictLetsB p env κ c = true) (hrp : RunPair p env κ c t e)
    (heqn : ∀ thm body, p.table.resolveOf c = some (.eqn thm body) →
      ∃ d, eqnData? env (κ c) (κ thm) = some d ∧ EqnShape env κ c thm d) :
    StrictLetsOk env true t e :=
  fun _ => strictLets_of_check h hrp heqn

/-- **The run terms run strictly**: as `runs_of_sites`, where every run pair of `S` meets the
strict conditions. -/
theorem runs_of_sitesS (hL : LawsCore M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop} (hG : GroundFacts p env κ lpsOf ann S)
    (hT : SitesOk M p κ lpsOf ann S)
    (hStr : ∀ c t e, S c → RunPair p env κ c t e → StrictLetsOk env true t e)
    {c : CId} {ls : Levels} {t : Term} {e : KExpr} (hS : S c)
    (hOk : Ok p ann c ls) (hrp : RunPair p env κ c t e) {φ : LevelParam → Nat}
    (hlv : LvAt φ (lpsOf c) ls) : RunsS true M κ (Ok p ann) (lpsOf c) ls φ [] [] t e := by
  have hcorr : TermCorrS κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf => exact hG.values c _ _ _ _ _ _ hS hr hd hf
    | eqn hr hsh => exact (hG.eqns c _ _ hS hr).2 _ hsh
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hterm : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  exact runs_of_corrS hcorr hden (hT c ls t e hS hOk hrp φ hlv)
    (fun d us h => hG.okClosed c ls hS hOk t hterm d us h) (hG.wits c t e hS hrp)
    (hStr c t e hS hrp)

end Sem

end IxCC.Grounding
