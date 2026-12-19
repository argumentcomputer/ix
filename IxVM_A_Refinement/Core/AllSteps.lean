import IxVM_A_Refinement.Subst.Steps
import IxVM_A_Refinement.Nat.Steps
import IxVM_A_Refinement.Levels.Spec
import IxVM_A_Refinement.Whnf.Steps
import IxVM_A_Refinement.DefEq.Steps
import IxVM_A_Refinement.Infer.Steps
import IxVM_A_Refinement.Roles.Steps
import IxVM_A_Refinement.Callees.Steps

/-! # Registry step closure and `CoreObligation` at `baseSeams`

`scoped_steps_base` combines the step theorems of all nine registry families (`Fn`) into
`Steps c`, closing the strong induction (`Registry.induction`), from the facts stated before the
registry and the firing of the projection guards at the context. `scoped_steps` is the same from
the facts a prefix carries. `all_steps` explicitly embeds the historical unrestricted package.
From that induction on call-list length,
`core_baseSeams` discharges `IxVM.Consistency.Core baseSeams` (`whnf`, `k_is_def_eq`, `k_infer` up to
`View.HashedCollision`), giving `coreObligation_baseSeams : IxVM.Consistency.CoreObligation baseSeams`. -/

namespace IxVM.Refinement.Core

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

/-- **One step per function of the `LevelOps` family.** -/
theorem levelOps_step (c : ScopedCtx) :
    ∀ (f : Specs.LevelOps.Fn) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)), ObsFn W (Fn.levelOps f).name args h r h' cs → IH c cs →
      (Fn.levelOps f).spec c args h r h' cs
  | .level_leq, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelLeq_step ev
  | .level_equal, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelEqual_step ev
  | .level_is_not_zero, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelIsNotZero_step ev
  | .level_struct_eq, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelStructEq_step ev
  | .level_max, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelMax_step ev
  | .level_imax, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelIMax_step ev
  | .level_reduce, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelReduce_step ev
  | .level_inst_params, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelInstParams_step ev
  | .level_list_inst, _, _, _, _, _, ev, _ => IxVM.Refinement.Levels.levelListInst_step ev

/-- Every registered function satisfies its step under the selected-call contracts and the firing
of the projection guards at the context. -/
theorem scoped_steps_base (c : ScopedCtx) (hc : ScopedCoreBase c) (hfire : ProjGuardFires c) :
    Steps c
  | .subst f, _, _, _, _, _, ev, ih => subst_step c f _ _ _ _ _ ev ih
  | .levels f, _, _, _, _, _, ev, ih => levels_step c f _ _ _ _ _ ev ih
  | .levelOps f, _, _, _, _, _, ev, ih => levelOps_step c f _ _ _ _ _ ev ih
  | .whnf f, _, _, _, _, _, ev, ih => whnf_family_step c hc f _ _ _ _ _ ev ih
  | .defEq f, _, _, _, _, _, ev, ih => defEq_step c hc f _ _ _ _ _ ev ih
  | .infer f, _, _, _, _, _, ev, ih => infer_step c hc hfire f _ _ _ _ _ ev ih
  | .nat f, _, _, _, _, _, ev, ih => nat_step c hc f _ _ _ _ _ ev ih
  | .roles f, _, _, _, _, _, ev, ih => roles_step c hc f _ _ _ _ _ ev ih
  | .callees f, _, _, _, _, _, ev, ih => callees_step c hc f _ _ _ _ _ ev ih

/-- Every registered function satisfies its step under the facts a prefix carries: the
selected-call contracts, with the load contract's firing of every stored projection table read
at the context. -/
theorem scoped_steps (c : ScopedCtx) (hc : ScopedCoreFacts c) : Steps c :=
  scoped_steps_base c hc.base hc.fires

/-- Explicit compatibility for the historical unrestricted context package. -/
theorem all_steps (c : Ctx) (hc : CoreFacts c) : Steps (ScopedCtx.unrestricted c) :=
  scoped_steps_base (ScopedCtx.unrestricted c) (ScopedCoreBase.ofUnrestricted hc)
    hc.loads.projGuardFires

/-- **`Core` at `baseSeams`**: weak head normalization, definitional equality, and
full-grade type inference refine `Ix.Kernel.Rules.{Red,DefEq,Infer}` up to hashed collision. -/
theorem core_baseSeams : IxVM.Consistency.Core baseSeams := by
  rintro E env ⟨κ, Γ⟩ d rc types heap after cs ⟨t, lim, hκ, hrc, hty, hs, henv, hloads⟩ hbd
  dsimp only [Ghost.κ, Ghost.Γ] at hκ hty hs
  subst hκ
  let c : Ctx := ⟨E, env, t, lim⟩
  let sc := ScopedCtx.unrestricted c
  have hc : CoreFacts c := ⟨henv, hloads⟩
  have htypes : sc.types Γ heap d types := ⟨hty, hs⟩
  by_cases hcol : View.HashedCollision { env := E } [] cs
  · exact ⟨fun _ _ _ _ _ => .inl hcol, fun _ _ _ _ _ _ _ => .inl hcol, fun _ _ _ _ _ => .inl hcol⟩
  · have hgood : CoreGood sc cs := CoreGood.unrestricted ⟨hcol, hbd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e r te ev hte
      exact .inr (Registry.induction sc (all_steps c hc) (.whnf .whnf)
        [rc, e, types] heap r after cs ev rc e types rfl hgood hrc d Γ htypes te hte)
    · intro a b ta tb ev hta htb
      exact .inr (Registry.induction sc (all_steps c hc) (.defEq .k_is_def_eq)
        [rc, a, b, types] heap (.field 1) after cs ev rc a b types rfl hgood hrc d Γ htypes ta tb
        hta htb NatAux.field_one_ne_zero)
    · intro e r te ev hte
      exact .inr (Registry.induction sc (all_steps c hc) (.infer .k_infer)
        [rc, e, types] heap r after cs ev rc e types rfl hgood hrc d Γ htypes te hte)

/-- **`CoreObligation` at `baseSeams`.** -/
theorem coreObligation_baseSeams : IxVM.Consistency.CoreObligation baseSeams := fun _ _ _ => core_baseSeams

end IxVM.Refinement.Core
