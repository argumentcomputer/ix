import Ix.Cert.MultiStarkSource.Obs.Sv4Shard
import Aiur.Generic.Derive.ObsG
import Aiur.Generic.Refinement.ObsG

set_option autoImplicit false

/-! Oracle-parameterized path lemmas (`PathG`, `obsG`, and segment lemmas `SegG*` / `segG*`)
for `StarkVerifier::verify_shard` in `MultiStarkSource.Aggregate.Obs`, derived via
`Aiur.Generic.Derive.ObsG.run` under `Target.obsGenerous`.

Reuses `MultiStarkSource.Aggregate.Obs.W` and `MultiStarkSource.Aggregate.Obs.Names.*` from
`Ix.Cert.MultiStarkSource.Obs.Sv4Shard` without declaring any new `Obs.Names.*` entries. -/

open Lean Elab Command Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let name := "StarkVerifier::verify_shard"
  let _ : Target MultiStark.F := { aggregateTarget with obsGenerous := [name] }
  let table ← match ObsG.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "oracle path lemmas: {e}"
  let run := ObsG.run table MultiStarkSource.Aggregate.source (· == name)
  unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == 1 do
    throwError "oracle path lemmas: `{name}` is not derived: {run.report} / {run.failures}"
  elabText "oracle path lemmas (StarkVerifier::verify_shard)" (run.text MultiStark.F)

/-- info: 'MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obsG
