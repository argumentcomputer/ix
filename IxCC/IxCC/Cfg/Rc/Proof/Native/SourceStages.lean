import IxCC.Cfg.Rc.Proof.Native.RawSource

/-! Actual accepted public output is reached through source-only pruning,
source-only splitting and the final whole-program split. The composed relation
preserves memory, results and clock charges. It does not assume the missing
source-to-physical execution theorem. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

def sourceStageRel (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (_funcs : List Lir.Func) (_main : Nat) (source target : Lir.State) : Prop :=
  ∃ pruned, Lir.StateRel (sourcePruneLabels P pairs) source pruned ∧
    Lir.StateRel (sourceSplitLabels config P pairs) pruned target

theorem sourceStageRel_memory {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {main : Nat}
    {source target : Lir.State} (related : sourceStageRel config P pairs funcs main source target) :
    target.mem = source.mem ∧ target.ctx = source.ctx := by
  obtain ⟨pruned, first, second⟩ := related
  exact ⟨second.1.trans first.1, second.2.1.trans first.2.1⟩



end IxCC.Cfg.Rc.Public.Spec
