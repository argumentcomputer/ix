module

public import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
public import IxCK.Kernel.Model.StoreFold
public import IxCK.Kernel.Model.FoldUJND

@[expose] public section

/-!
# The store invariant over the uniform inductive route

The fold of `StoreFold.lean` with the uniform installer's route (`BlockRouteJ`) as the inductive
kind: every step keeps `EnvWF`, `RecCtorsStored` and `ProjOkT` (`storeInv_blockRouteJ` at an
inductive declaration), so every environment a run reaches from the empty one satisfies them.
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel.Open (StoreInv)
open Ix.Kernel (Env ConstantInfo Declaration rulesJND_to_rulesJ)

variable {md : Mode}

/-- **The uniform inductive route keeps the store invariant.** -/
theorem storeInv_indRoutesJU {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} (h : StoreInv env)
    (hr : BlockRouteJ J env block nP env₂) : StoreInv env₂ :=
  storeInv_blockRouteJ hfr h hr

/-- **The fold keeps the store invariant over the uniform inductive route**, at a package whose
annotations keep scoping. -/
theorem storeInv_declsRunJU {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e)
    {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ J (BlockRouteJ J) env ds env' → StoreInv env → StoreInv env' := by
  intro hds
  induction hds with
  | nil => exact id
  | cons hd _ ih =>
    intro h
    exact ih (storeInv_declRunJ hfr (fun hI => storeInv_indRoutesJU hfr h hI) h hd)

/-- **The fold over derivations keeps the store invariant** over the uniform inductive route. -/
theorem storeFoldRoutesU {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env' → StoreInv env → StoreInv env' :=
  storeInv_declsRunJU judgeFrames_rulesJ

/-- **Every environment a run over derivations reaches from the empty one satisfies the store
invariant**, over the uniform inductive route. -/
theorem storeInv_of_runU {env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJ (BlockRouteJ rulesJ) Env.empty ds env') : StoreInv env' :=
  storeFoldRoutesU h StoreInv.empty

/-- Every `rulesJND` declaration step over the uniform inductive route preserves `StoreInv`. -/
theorem declRunJ_preserves_storeInv_rulesJNDU {env env₂ : Env md} {d : Declaration md}
    (hS : StoreInv env)
    (hrun : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂) :
    StoreInv env₂ :=
  storeFoldRoutesU (.cons (hrun.mapJ_blockRoute rulesJND_to_rulesJ) .nil) hS

end Ix.Kernel.Model
