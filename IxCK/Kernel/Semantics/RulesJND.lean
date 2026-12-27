module

public import IxCK.Kernel.Semantics.DeclWeaken
public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Rules.ThmBlind

@[expose] public section

/-!
# Theorem-value-blind judgement package (`Semantics.rulesJND`)

Defines `Semantics.rulesJND` — identical to `Model.rulesJ` except every
environment-dependent rules judgement runs over `env.eraseThmVals` (where
`Red.deltaThm` is vacuously uninhabited) — together with its weakening instance
`Semantics.judgementsWeaken_rulesJND`.

Split out of `Verify/CoreFastThmBlind.lean` so uniform-inductive modules (such
as `Model/Inductives/Uniform/WhnfJudge.lean`) can reference `rulesJND` without
importing `CoreFastThmBlind`.
-/

namespace Ix.Kernel

/-- **`Red.deltaThm`-free judgement package** (`rulesJND`): identical to `Model.rulesJ`
except every environment-dependent rules judgement runs over `env.eraseThmVals`
(where `Red.deltaThm` is vacuously uninhabited), while `thmValue` still stores
the real annotated proof term `v'`. -/
def Semantics.rulesJND : Semantics.Judgements md where
  annot _env d e e' := Rules.Annot d e e'
  infer env d e t := Rules.InferND env .full d e t
  defeq env d a b := Rules.DefEqND env d a b
  sort env d t u := Rules.RedND env d t (.sort u)
  isZero u := ∀ φ : LevelParam → Nat, Level.eval φ u = 0
  thmValue _ v' := v'

theorem Semantics.judgementsWeaken_rulesJND :
    Semantics.JudgementsWeaken (Semantics.rulesJND (md := md)) where
  annot := fun _ h => h
  infer := fun hx h => Rules.InferND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h
  defeq := fun hx h => Rules.DefEqND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h
  sort := fun hx h => Rules.RedND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h

end Ix.Kernel
