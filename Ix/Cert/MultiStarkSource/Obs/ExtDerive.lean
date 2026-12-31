import Ix.Cert.MultiStarkSource.Obs.Names
import Ix.Cert.MultiStarkSource.Derive
import Aiur.Generic.Derive.ObsExt
import Aiur.Generic.Refinement.ObsExt

set_option autoImplicit false

/-! # Path lemmas with the extended deriver

The commands that declare `«f».Path` and `«f».obs` (`MultiStarkSource.Aggregate.Obs`) for
functions the deriver of `Obs.Rest` skips and the extended deriver
(`Aiur.Generic.Derive.ObsExt`: tuple patterns on hint values, or-patterns of constants)
handles. The functions are named; each is derived under the larger caps (`Target.obsGenerous`).

* `#multistark_obs_ext_names "M::f" …` declares, in `Obs.Names`, the instance names and
  constant facts the named functions' path lemmas normalize and `Obs.Names` lacks. It is run
  once, over every function a module below derives, so that those modules can be imported
  together.
* `#multistark_obs_ext "M::f" …` declares the path lemmas of the named functions. A function
  that the plain deriver derives, or whose path lemma is declared already, is an error. -/

namespace MultiStarkSource.Derive
open Lean Elab Command
open Aiur.Generic.Derive

/-- The aggregator's target with the named functions under the larger caps. -/
@[instance_reducible]
def extTarget (names : List String) : Target MultiStark.F :=
  { aggregateTarget with obsGenerous := names }

/-- The extended deriver's run over the named functions. -/
def extRunPure (names : List String) : Except String ObsExt.Run :=
  letI : Target MultiStark.F := extTarget names
  (ObsExt.nameTable MultiStark.F).map fun table =>
    -- The equal-first-half path projects 128 bytes and packs 32 words
    -- before its second comparison. Keep all of those facts.
    ObsExt.runWithFactLimit table MultiStarkSource.Aggregate.source (names.contains ·)
      (fun n => if n == "Aggregation::aggr_address_order" then 180 else 150)

/-- The functions among `names` that `Obs.Rest`'s deriver derives, under its caps. -/
def plainDerived (names : List String) : List String :=
  letI : Target MultiStark.F := aggregateTarget
  match Obs.nameTable MultiStark.F with
  | .ok table =>
    (Obs.run table MultiStarkSource.Aggregate.source (names.contains ·)).derived.toList.map (·.name)
  | .error _ => []

/-- The shared names the run's path lemmas normalize that `known` does not hold. -/
def extNamesText (names : List String) (run : ObsExt.Run) (known : String → Bool) : String := Id.run do
  let mut decls : String := ""
  let mut seen : Std.HashSet String := {}
  for d in run.derived do
    for (n, lit, inst) in d.abbrevs do
      unless known n || seen.contains n do
        seen := seen.insert n
        decls := decls ++ s!"/-- The instance `{n}`. -/\nabbrev «{n}» : String := {q lit}\n\n" ++
          (if inst.isEmpty then "" else
            s!"theorem «{n}».symbol : ({inst}).symbol = «{n}» := by decide +kernel\n\n")
    for (n, st, prf) in d.names do
      unless known n || seen.contains n do
        seen := seen.insert n
        decls := decls ++ s!"theorem {n} : {st} := {prf}\n\n"
  letI : Target MultiStark.F := extTarget names
  return ObsExt.openText MultiStark.F ++ "namespace Names\n\n" ++ decls ++ "end Names\n\n" ++
    ObsExt.closeText MultiStark.F

/-- The path lemmas' text of the run. -/
def extText (names : List String) (run : ObsExt.Run) : String :=
  letI : Target MultiStark.F := extTarget names
  run.text MultiStark.F

/-- The extended deriver's run over the named functions; each must be derived. -/
def extRun (names : List String) : CommandElabM ObsExt.Run := do
  let run ← match extRunPure names with
    | .ok run => pure run
    | .error e => throwError "path lemmas: {e}"
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
    throwError "path lemmas: not every function named is derived: {run.report}"
  return run

/-- The Lean name of a declaration of `Obs.Names`. -/
def namesDecl (n : String) : Name := (`MultiStarkSource.Aggregate.Obs.Names).str n

syntax "#multistark_obs_ext_names" (ppSpace str)+ : command

elab_rules : command
  | `(#multistark_obs_ext_names $names*) => do
    let names := names.toList.map (·.getString)
    let run ← extRun names
    let env ← getEnv
    elabText "path lemmas (names of the extended deriver)"
      (extNamesText names run fun n => env.contains (namesDecl n))

syntax "#multistark_obs_ext" (ppSpace str)+ : command

elab_rules : command
  | `(#multistark_obs_ext $names*) => do
    let names := names.toList.map (·.getString)
    let env ← getEnv
    for n in names do
      if env.contains (((`MultiStarkSource.Aggregate.Obs).str n).str "obs") then
        throwError "path lemmas: `{n}` is declared already"
    let plain := plainDerived names
    unless plain.isEmpty do
      throwError "path lemmas: the plain deriver derives {plain}"
    let run ← extRun names
    elabText "path lemmas" (extText names run)

end MultiStarkSource.Derive
