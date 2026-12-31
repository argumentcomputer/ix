import Ix.Cert.Aggr.V7PairDecls

set_option autoImplicit false

open Ix.Cert.Aggr.V7Child in
run_cmd do
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "Pair"
  Aiur.Generic.Derive.deriveLookup Pair.program
  let (shared, text) ← Lean.ofExcept (renderPaths "Pair" Pair.program)
  Aiur.Generic.Derive.elabText "pair names" shared
  Aiur.Generic.Derive.elabText "pair paths" text
