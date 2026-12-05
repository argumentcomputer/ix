import IxCCTests.IxMP.Ground
import IxCCTests.IxMP.GroundExe

/-- `ixmp-ground CLOSURE.ixe EQUATIONS.json ROOT [LABEL]`: the grounded verifier's verdict on the
program compiled plain RC by the tool itself (`IxCCTests.IxMP.Ground`). Exit `0` accepted, `1`
refused, `2` not compiled, `3` a negative control accepted (the relaxed `proj` conjunct's: each
structure it admits because every field is a proof, with its projection guards set to a data sort).

`ixmp-ground --exe EXE CLOSURE.ixe EQUATIONS.json [LABEL]`: the grounded verifier's verdict on the
executable file `EXE` as `ixcc compile … --embed-cert --cert-mode 01` wrote it, with its embedded
certificate (`--opt` included), and three negative controls (`IxCCTests.IxMP.GroundExe`). Exit `0`
accepted with every control refused, `1` refused, `2` not read, `3` a control accepted. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "--exe" :: exe :: ixe :: eqs :: rest =>
    let label := rest.head?.getD exe
    match ← IxCCTests.IxMP.GroundExe.runExe exe ixe eqs with
    | some res =>
      for line in res.verdict.render label do IO.println line
      for (name, acc) in res.controls do
        IO.println s!"  control {name}: {if acc then "ACCEPTED (failure)" else "refused"}"
      if res.controls.any (·.2) then return 3
      return if res.verdict.accepted then 0 else 1
    | none =>
      IO.println s!"ground {label}: not read"
      return 2
  | ixe :: eqs :: root :: rest =>
    let label := rest.head?.getD ixe
    match ← IxCCTests.IxMP.Ground.run ixe eqs root with
    | some v =>
      for line in v.render label do IO.println line
      if v.controlFailed then return 3
      return if v.accepted then 0 else 1
    | none =>
      IO.println s!"ground {label}: not compiled"
      return 2
  | _ =>
    IO.eprintln "usage: ixmp-ground CLOSURE.ixe EQUATIONS.json ROOT [LABEL]\n       \
      ixmp-ground --exe EXE CLOSURE.ixe EQUATIONS.json [LABEL]"
    return 2
