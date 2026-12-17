module

public import Cli
public import Ix.Cli.Options
public import Ix.Cli.ServeCmd
public import Ix.Cli.ConnectCmd

/-! # `ix dev net <serve|put|get>`: Experimental P2P Object Transfer

Groups the experimental Iroh server (`serve`) and binary-safe client (`put`, `get`)
under `ix dev net`. -/

public section

open Ix.Cli.Options in
def netCmd : Cli.Cmd :=
  mkGroupCmd
    "net"
    "Experimental Iroh P2P object transfer (`serve`, `put`, `get`)."
    #[serveCmd, Ix.Cli.ConnectCmd.putCmd, Ix.Cli.ConnectCmd.getCmd]

end
