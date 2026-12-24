module

public import Cli
public import Ix.Cli.Options
public import Ix.Cli.PackCmd
public import Ix.Cli.MergeCmd
public import Ix.Cli.AddrOfCmd
public import Ix.Cli.NameOfCmd

/-! # `ix env <pack|merge|addr|name>`: `.ixe` Environment Utilities

Symmetric namespace grouping all `.ixe` file manipulation and lookup operations:
- `ix env pack <file.ixe>` — extract single-root bundle or multi-root closure
- `ix env merge <pieces…> -o <out.ixe>` — materialize anonymous union of pieces or `.ixc` catalog
- `ix env addr <name> [--ixe <file.ixe>]` — resolve Lean name to 64-hex address
- `ix env name <addr> --ixe <file.ixe>` — reverse-lookup 64-hex address to display name(s)
-/

public section

open Ix.Cli.Options in
def envCmd : Cli.Cmd :=
  mkGroupCmd
    "env"
    "Inspect, pack, and merge `.ixe` environment artifacts (`pack`, `merge`, `addr`, `name`)."
    #[packCmd, mergeCmd, addrOfCmd, nameOfCmd]

end
