import IxCCAiur.Translate.Front

/-! # ixvm-translate

`translate-dump`'s outputs (census tables, the data modules, the bottom-up order, the string
sites) computed on the source program the driver's front half returns, rather than on the data
tool's own front end. -/

open IxCC IxCC.AiurBackend

def main (args : List String) : IO UInt32 := do
  let uncertified := args.contains "--uncertified"
  let cleanArgs := args.filter (· != "--uncertified")
  let o ← IO.ofExcept (IxCC.Translate.Dump.parseArgs cleanArgs {})
  let root := if o.root.isEmpty then "IxCCAiur.IxVM.verify" else o.root
  let o := { o with root }
  let mode := if uncertified then "driver-uncertified" else "driver-certified"
  IO.eprintln s!"front: start ({mode}, root={root})"
  let (p, named) ←
    if uncertified then Translate.frontOfFiles o.ixe o.eq o.root
    else Translate.frontCertifiedOfFiles o.ixe o.eq o.root
  IxCC.Translate.Dump.runOn o p named
