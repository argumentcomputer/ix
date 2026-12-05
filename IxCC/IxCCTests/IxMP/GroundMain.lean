import IxCCTests.IxMP.Ground

/-- `ixmp-ground CLOSURE.ixe EQUATIONS.json ROOT [LABEL]`: the grounded verifier's verdict on the
program (`IxCCTests.IxMP.Ground`). Exit `0` accepted, `1` refused, `2` not compiled. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ixe :: eqs :: root :: rest =>
    let label := rest.head?.getD ixe
    match ← IxCCTests.IxMP.Ground.run ixe eqs root with
    | some v =>
      for line in v.render label do IO.println line
      return if v.accepted then 0 else 1
    | none =>
      IO.println s!"ground {label}: not compiled"
      return 2
  | _ =>
    IO.eprintln "usage: ixmp-ground CLOSURE.ixe EQUATIONS.json ROOT [LABEL]"
    return 2
