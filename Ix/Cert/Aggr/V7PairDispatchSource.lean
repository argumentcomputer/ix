import Ix.Cert.Aggr.V7PairDispatchDecls

set_option autoImplicit false

open Ix.Cert.Aggr.V7Child in
run_cmd do
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "PairDispatch"
  Aiur.Generic.Derive.deriveLookup PairDispatch.program
  let (shared, text) ← Lean.ofExcept (renderPaths "PairDispatch" PairDispatch.program)
  Aiur.Generic.Derive.elabText "dispatch names" shared
  Aiur.Generic.Derive.elabText "dispatch paths" text
