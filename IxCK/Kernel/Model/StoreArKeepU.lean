module

public import IxCK.Kernel.Model.StoreArKeep
public import IxCK.Kernel.Model.StoreCompanionsU

@[expose] public section

/-!
# The value step keeps `StoreArR`, over the uniform inductive route

A declaration step that stores one fresh definition, theorem or axiom keeps `StoreArR`
(`storeArR_declRunJU_value`), when its inductive declarations take the uniform installer's
route: that route stores only formers, constructors, recursors and projection tables
(`blockRoute_newSat`), so it never stores exactly one fresh value constant
(`not_value_blockRoute`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env ConstantInfo Declaration)

/-- **The uniform route does not store exactly one fresh value constant.** -/
theorem not_value_blockRoute {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {ci : ConstantInfo md}
    (hB : BlockRouteJ J env block nP env₂) (henv : env₂ = ⟨ci :: env.consts⟩)
    (hfresh : env.find? ci.name = none) (hval : IsValueCI ci) : False := by
  have hself : env₂.find? ci.name = some ci := by
    rw [henv]
    exact Ix.Kernel.Env.find?_cons_self ci env
  rcases blockRoute_newSat (Q := fun x => ¬ IsValueCI x) notValue_ind notValue_ctor
      notValue_rec notValue_proj hB _ _ hself with h | h
  · rw [hfresh] at h
    exact nomatch h
  · exact h hval

/-- **A declaration step that stores one fresh definition, theorem or axiom keeps `StoreArR`**,
over the uniform route. -/
theorem storeArR_declRunJU_value {env env₂ : Env md} {ci : ConstantInfo md}
    {d : Declaration md} (h : StoreArR env) (hfresh : env.find? ci.name = none)
    (hval : IsValueCI ci) (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂)
    (henv : env₂ = ⟨ci :: env.consts⟩) : StoreArR env₂ := by
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvf, rfl⟩ := hrun
    obtain rfl := cons_env_inj henv
    exact storeArR_cons h hfresh
      (ConstArR.of_thm ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfresh))
        ((arRes_of_valueFront hvf).mono (find?_cons_fresh_ext hfresh)))
      (fun ⟨_, _, _, he⟩ => nomatch he)
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, -⟩ := hrun
    obtain rfl := cons_env_inj henv
    exact storeArR_cons h hfresh
      (ConstArR.of_defn ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfresh))
        ((arRes_of_valueFront hvf).mono (find?_cons_fresh_ext hfresh)))
      (fun _ hcb => boolLvPinned_of_natOpGuard (hnat (natOpNames_contains_cmp hcb)).1 hcb)
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    obtain rfl := cons_env_inj henv
    exact storeArR_cons h hfresh
      (ConstArR.of_axiom ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfresh)))
      (fun ⟨_, _, _, he⟩ => nomatch he)
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact (not_self_cons henv).elim
    · obtain rfl := cons_env_inj henv
      exact storeArR_cons h hfresh
        (ConstArR.of_axiom ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfresh)))
        (fun ⟨_, _, _, he⟩ => nomatch he)
    · exact (not_self_cons henv).elim
  | basisDecl kind => exact (not_one_basis hrun henv).elim
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact (not_one_basis hrun henv).elim
    · exact (not_value_blockRoute hrun henv hfresh hval).elim
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact (not_one_basis hrun henv).elim
    · subst hrun
      exact (not_self_cons henv).elim

end Ix.Kernel.Model
