import IxCCTests.IxMP.ShapeT

/-- `ixmp-shape CLOSURE.ixe EQUATIONS.json ROOT [LABEL] [INPUT] [CLOCK]`: the Tier2 shape decision
with arrays on the program (`IxCCTests.IxMP.ShapeT`). `INPUT` is the root's `Nat` arguments,
comma-separated, for the negative control's SrcEval runs. Exit `0` accepted and every negative
control refused, `1` refused, `2` not compiled, `3` a negative control failed. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ixe :: eqs :: root :: rest =>
    let label := rest.head?.getD ixe
    let input : Option (List Nat) := (rest.drop 1).head?.map fun s =>
      (s.splitOn ",").filterMap String.toNat?
    let clock := ((rest.drop 2).head?.bind String.toNat?).getD 1000000
    IxCCTests.IxMP.ShapeT.run ixe eqs root label input clock
  | _ =>
    IO.eprintln "usage: ixmp-shape CLOSURE.ixe EQUATIONS.json ROOT [LABEL] [INPUT] [CLOCK]"
    return 2
