import IxCCAiur.Translate.Front

/-! # ixvm-translate

`translate-dump`'s outputs (census tables, the data modules, the bottom-up order, the string
sites) computed on the source program the driver's front half returns, rather than on the data
tool's own front end. -/

open IxCC IxCC.AiurBackend

def main (args : List String) : IO UInt32 := do
  let o ← IO.ofExcept (IxCC.Translate.Dump.parseArgs args {})
  let root := if o.root.isEmpty then "IxCCAiur.IxVM.verify" else o.root
  let o := { o with root }
  IO.eprintln s!"front: start (driver, root={root})"
  let (p, named) ← Translate.frontOfFiles o.ixe o.eq o.root
  IxCC.Translate.Dump.runOn o p named
