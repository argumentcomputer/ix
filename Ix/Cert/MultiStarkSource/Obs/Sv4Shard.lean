import Ix.Cert.MultiStarkSource.Obs.Gadgets

set_option autoImplicit false

/-! The path lemma of `StarkVerifier::verify_shard`: `«f».Path` and `«f».obs`
(`MultiStarkSource.Aggregate.Obs`). The function reads many variables, so it is derived under the
deriver's larger caps (`Target.obsGenerous`). The instance names and constant facts it uses that
the shared names (`Obs.Names`, derived under the default caps) do not declare are declared
here first, in the same namespace and form. -/

namespace MultiStarkSource.Derive

open Lean Elab Command

/-- The functions of this file. -/
def sv4ShardFns : List String := ["StarkVerifier::verify_shard"]

/-- The identifier of a declaration of the derived text, without guillemets. -/
private def bareName (s : String) : Name :=
  let s := if s.startsWith "«" && s.endsWith "»" then ((s.drop 1).dropEnd 1).toString else s
  Name.mkSimple s

/-- `#multistark_obs_sv4_shard` declares the missing shared names, then the path lemma of
`StarkVerifier::verify_shard`, under the larger caps. -/
elab "#multistark_obs_sv4_shard" : command => do
  let _tgt : Aiur.Generic.Derive.Target MultiStark.F :=
    { aggregateTarget with obsGenerous := sv4ShardFns }
  let table ← match Aiur.Generic.Derive.Obs.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "path lemmas: {e}"
  let run := Aiur.Generic.Derive.Obs.run table MultiStarkSource.Aggregate.source
    (fun n => sv4ShardFns.contains n)
  unless run.failures.isEmpty do
    throwError "path lemmas: {run.failures.toList}"
  let env ← getEnv
  let base : Name := `MultiStarkSource.Aggregate.Obs.Names
  let fresh (n : String) : Bool := !(env.contains (base ++ bareName n))
  let mut names : Array (String × String × String) := #[]
  let mut abbrevs : Array (String × String × String) := #[]
  for d in run.derived do
    for x in d.names do
      if fresh x.1 && !(names.any (·.1 == x.1)) then names := names.push x
    for x in d.abbrevs do
      if fresh x.1 && !(abbrevs.any (·.1 == x.1)) then abbrevs := abbrevs.push x
  let instances := abbrevs.toList.map fun (n, lit, inst) =>
    s!"abbrev «{n}» : String := {lit.quote}\n\n" ++
      (if inst.isEmpty then "" else
        s!"theorem «{n}».symbol : ({inst}).symbol = «{n}» := by decide +kernel\n\n")
  let lemmas := names.toList.map fun (n, st, prf) => s!"theorem {n} : {st} := {prf}\n\n"
  Aiur.Generic.Derive.elabText "path lemmas (missing shared names)"
    (Aiur.Generic.Derive.Obs.openText MultiStark.F ++ "namespace Names\n\n" ++
      String.join (instances ++ lemmas) ++ "end Names\n\n" ++
      Aiur.Generic.Derive.Obs.closeText MultiStark.F)
  Aiur.Generic.Derive.elabText "path lemmas" (run.text MultiStark.F)

end MultiStarkSource.Derive

#multistark_obs_sv4_shard
