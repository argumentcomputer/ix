import IxVM_A.Obs.Names

/-! The path lemmas of `KernelModeled::check_modeled_pos_aug`, derived under generous caps
in a dedicated module so `IxVM_A.Obs.Names` and the rest of `IxVM_A.Obs` remain unchanged. -/

section
open Aiur.Generic

local instance (priority := high) : Derive.Target IxVM_A.F :=
  { IxVM_A.Derive.target with
    obsGenerous := "KernelModeled::check_modeled_pos_aug" :: IxVM_A.Derive.target.obsGenerous }

run_cmd do
  let .ok tbl := Derive.Obs.nameTable IxVM_A.F | throwError "path lemmas: name table failed"
  let r := Derive.Obs.run tbl IxVM_A.source (· == "KernelModeled::check_modeled_pos_aug")
  unless r.failures.isEmpty do
    throwError "path lemmas: {"\n".intercalate r.failures.toList}"
  if r.derived.isEmpty then
    throwError "path lemmas: check_modeled_pos_aug was not derived"
  let env ← Lean.getEnv
  let mut missingAbbrevs : Array (String × String × String) := #[]
  let mut missingNames : Array (String × String × String) := #[]
  for d in r.derived do
    for x in d.abbrevs do
      let nm := `IxVM.Refinement.Obs.Names ++ Lean.Name.mkSimple x.1
      if !env.contains nm && !missingAbbrevs.any (· == x) then
        missingAbbrevs := missingAbbrevs.push x
    for x in d.names do
      let nm := `IxVM.Refinement.Obs.Names ++ Lean.Name.mkSimple x.1
      if !env.contains nm && !missingNames.any (·.1 == x.1) then
        missingNames := missingNames.push x
  unless missingAbbrevs.isEmpty && missingNames.isEmpty do
    let instances : List String := missingAbbrevs.toList.map fun (n, lit, inst) =>
      s!"/-- The instance `{n}`. -/\nabbrev «{n}» : String := {Derive.q lit}\n\n" ++
      (if inst.isEmpty then "" else
        s!"theorem «{n}».symbol : ({inst}).symbol = «{n}» := by decide +kernel\n\n")
    let lemmas : List String := missingNames.toList.map fun (n, st, prf) =>
      s!"theorem {n} : {st} := {prf}\n\n"
    let shared := Derive.Obs.openText IxVM_A.F ++ "namespace Names\n\n" ++
      String.join (instances ++ lemmas) ++ "end Names\n\n" ++ Derive.Obs.closeText IxVM_A.F
    Derive.elabText "path lemmas (extra shared names)" shared
  Derive.elabText "path lemmas" (r.text IxVM_A.F)

end
