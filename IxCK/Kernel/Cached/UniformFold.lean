module

public import IxCK.Kernel.Cached.UniformBlock
public import IxCK.Kernel.Cached.Policy
public import IxCK.Kernel.Frontend.PrepareStored

@[expose] public section

namespace Ix.Kernel.Cached

open Ix.Kernel.Frontend (WithStored)

variable {md : Mode}

/-- Inductive declarations consume their own stored records during installation.
The deferred checks for values retain the visibility bound of their original prefix. -/
@[specialize mode md] def annotDeclStepU (mode : CheckMode) (policy : AxiomPolicy)
    (ev : Evidences md) (p : Nat × FEnv md × Array (PendingCheck md))
    (entry : WithStored md) :
    StateT (CState md) (Except (CheckError md × Nat)) (Nat × FEnv md × Array (PendingCheck md)) :=
  match entry.1 with
  | .indDecl block nP => fun s =>
    match checkIndDeclUFC mode p.2.1 block nP entry.2 s with
    | .error e => .error (e, p.1)
    | .ok (fe, s') => .ok ((p.1 + 1, fe, p.2.2), s')
  | d => annotDeclStepUnder mode policy ev p d

/-- The paired declaration fold uses the same parallel value checks and unit
boundaries as the unpaired fold. -/
@[specialize mode md] def checkDeclsStored (mode : CheckMode) (policy : AxiomPolicy)
    (ev : Evidences md) (ds : Array (WithStored md)) (cfg : FoldConfig := {}) :
    Except (CheckError md × Nat) (Env md) := do
  let (p, _) ← (ds.foldlM (annotDeclStepU mode policy ev) (0, mkFEnv Env.empty, #[]))
    { core := cfg.core }
  checkPendingTasks mode p.2.1 p.2.2 cfg.workers cfg.core
  checkUnits (ds.map Prod.fst)
  pure p.2.1.env

theorem checkDeclsStored_cfg (mode : CheckMode) (policy : AxiomPolicy) (ev : Evidences md)
    (ds : Array (WithStored md)) (cfg : FoldConfig) :
    checkDeclsStored mode policy ev ds cfg =
      checkDeclsStored mode policy ev ds { core := cfg.core } := by
  simp only [checkDeclsStored, checkPendingTasks_eq]

/-- On streams without eligible user axioms, no step can depend on the axiom policy. -/
theorem checkDeclsStored_strict_of_nil (mode : CheckMode) (policy : AxiomPolicy)
    (ev : Evidences md) (ds : Array (WithStored md)) (cfg : FoldConfig)
    (hnone : userAxiomsOfDecls (ds.map Prod.fst).toList = []) :
    checkDeclsStored mode policy ev ds cfg = checkDeclsStored mode .strict ev ds cfg := by
  have hstep : ∀ entry ∈ ds.toList, ∀ p s,
      annotDeclStepU mode policy ev p entry s = annotDeclStepU mode .strict ev p entry s := by
    rintro ⟨d, r⟩ hd p s
    have hn : d.userAxiom? = none := by
      cases hu : d.userAxiom? with
      | none => rfl
      | some cv =>
        have hm : cv ∈ userAxiomsOfDecls (ds.map Prod.fst).toList :=
          List.mem_filterMap.mpr ⟨d, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, hd, rfl⟩, hu⟩
        rw [hnone] at hm
        exact (List.not_mem_nil hm).elim
    have he := annotDeclStepUnder_congr (p₁ := policy) (p₂ := .strict) mode ev p d
      (admits_eq_of_userAxiom?_none hn)
    cases d with
    | indDecl => rfl
    | _ => exact congrFun he s
  unfold checkDeclsStored
  rw [← Array.foldlM_toList, ← Array.foldlM_toList, foldlM_stateT_congr ds.toList hstep]

end Ix.Kernel.Cached
