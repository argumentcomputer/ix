import Ix.Cert.MultiStarkSource.Obs.Rest

set_option autoImplicit false

/-! The path lemma of the PCS entry `Pcs::pcs_fri_verify`: `«Pcs::pcs_fri_verify».Path` and
`«Pcs::pcs_fri_verify».obs` (`MultiStarkSource.Aggregate.Obs`).

Its body binds many locals, so it is derived under the deriver's larger caps
(`Target.obsGenerous`). It names a few instances (`Lists::length` at the proof's record types)
and normalization lemmas that no other function names, so the shared names it needs and
`Obs.Names` lacks are declared here first, in `Obs.Names`. -/

namespace MultiStarkSource.Derive
open Lean Elab Command
open Aiur.Generic.Derive

/-- The aggregator's target with `Pcs::pcs_fri_verify` derived under the larger caps. -/
@[instance_reducible]
def pcsEntryTarget : Target MultiStark.F :=
  { aggregateTarget with obsGenerous := ["Pcs::pcs_fri_verify"] }

/-- Derive `Pcs::pcs_fri_verify`, declaring first the shared names `Obs.Names` lacks. -/
def pcsEntryRun [Target MultiStark.F] : CommandElabM Unit := do
  let table ← match Obs.nameTable MultiStark.F with
    | .ok table => pure table
    | .error e => throwError "path lemmas: {e}"
  let run := Obs.run table MultiStarkSource.Aggregate.source (· == "Pcs::pcs_fri_verify")
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == 1 do
    throwError "path lemmas: `Pcs::pcs_fri_verify` is not derived: {run.report}"
  let env ← getEnv
  let known (n : String) : Bool := env.contains ((`MultiStarkSource.Aggregate.Obs.Names).str n)
  let mut decls : String := ""
  for d in run.derived do
    for (n, lit, inst) in d.abbrevs do
      unless known n do
        decls := decls ++ s!"/-- The instance `{n}`. -/\nabbrev «{n}» : String := {q lit}\n\n" ++
          (if inst.isEmpty then "" else
            s!"theorem «{n}».symbol : ({inst}).symbol = «{n}» := by decide +kernel\n\n")
    for (n, st, prf) in d.names do
      unless known n do
        decls := decls ++ s!"theorem {n} : {st} := {prf}\n\n"
  elabText "path lemmas (names of the PCS entry)"
    (Obs.openText MultiStark.F ++ "namespace Names\n\n" ++ decls ++ "end Names\n\n" ++
      Obs.closeText MultiStark.F)
  elabText "path lemmas" (run.text MultiStark.F)

elab "#multistark_obs_pcs_entry" : command =>
  letI : Target MultiStark.F := pcsEntryTarget
  pcsEntryRun

end MultiStarkSource.Derive

#multistark_obs_pcs_entry
