import Ix.Cert.Aggr.V7QuadDecls

set_option autoImplicit false

open Ix.Cert.Aggr.V7Child in
run_cmd do
  letI : Aiur.Generic.Derive.Target MultiStark.F := target "Quad"
  Aiur.Generic.Derive.deriveLookup Quad.program
  let (shared, text) ← Lean.ofExcept (renderPaths "Quad" Quad.program)
  Aiur.Generic.Derive.elabText "quad names" shared
  Aiur.Generic.Derive.elabText "quad paths" text
