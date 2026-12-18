module

public import IxCK.Kernel.Model.ThmLevels
public import IxCK.Kernel.Model.StoreCompanionsU

@[expose] public section

/-!
# `ThmLevels` along a run over the uniform inductive route

Every declaration step whose inductive declarations take the uniform installer's route keeps
`ThmLevels`: the theorem step checks the stored value's level parameters, and no other step
stores a theorem (`blockRoute_newSat_noThm` for the route).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env ConstantInfo Declaration ThmLevels)

/-- **Every declaration step over derivations keeps `ThmLevels`**, over the uniform route. -/
theorem thmLevels_declRunJU {env env₂ : Env md} {d : Declaration md} (h : ThmLevels env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) : ThmLevels env₂ := by
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvf, rfl⟩ := hrun
    intro n cv' v hf
    rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · obtain ⟨rfl, rfl⟩ := ConstantInfo.thmInfo.inj (Option.some.inj hf)
      exact hvf.2.2.2.1
    · exact h n cv' v hf
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact ThmLevels.step_noThm h (NewSat.cons (fun _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact ThmLevels.step_noThm h (NewSat.cons (fun _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · exact ThmLevels.step_noThm h (NewSat.cons (fun _ _ heq => nomatch heq))
    · exact h
  | basisDecl kind => exact ThmLevels.step_noThm h (basis_newSat_noThm hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact ThmLevels.step_noThm h (basis_newSat_noThm hrun)
    · exact ThmLevels.step_noThm h (blockRoute_newSat_noThm hrun)
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact ThmLevels.step_noThm h (basis_newSat_noThm hrun)
    · subst hrun
      exact h

/-- **Along a run over the uniform route, `ThmLevels` holds**, from an environment where it
does. -/
theorem thmLevels_declsRunJU {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env') :
    ThmLevels env → ThmLevels env' := by
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih (thmLevels_declRunJU h hd)

end Ix.Kernel.Model
