import Lean

/-! # `kernel_rfl`: close `a = b` by `Eq.refl a`, decided by the kernel alone

`rfl` has the elaborator decide `a =?= b` itself (`Meta.isDefEq`, far slower than the kernel on a
long computation) before the kernel checks the proof again. `kernel_rfl` builds `@Eq.refl α a`
and adds it as an auxiliary lemma of type `a = b` (`mkAuxLemma`, as `decide +kernel` adds its
proof), so only the kernel's definitional-equality check decides the equation: when `a` is a
closed computation and `b` a literal, the kernel reduces the computation. The proof term is
`Eq.refl`, which a `check` claim of the theorem has its checker decide the same way
(`IxCCTests.EvalCert.RecheckFibCheck`). -/

namespace IxCCTests.EvalCert.KernelRfl

open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let some (α, a, _) := type.eq? | throwError "kernel_rfl: the goal is not an equation"
    let u ← getLevel α
    let pf := mkApp2 (mkConst ``Eq.refl [u]) α a
    let levelsInType := (collectLevelParams {} type).params
    let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
    let name ← withOptions (Elab.async.set · false) do mkAuxLemma lemmaLevels type pf
    goal.assign (mkConst name (lemmaLevels.map .param))
    replaceMainGoal []

end IxCCTests.EvalCert.KernelRfl
