module

public import Cli
public import Ix.Iroh.Serve
public import Ix.Cli.Options

/-! # `ix dev net serve`: Experimental Iroh P2P Server

Starts an ephemeral in-memory Iroh QUIC server for P2P object transfer (`RUST_LOG` controls Rust logging). -/

public section

namespace Ix.Cli.ServeCmd

def runServe (_p : Cli.Parsed) : IO UInt32 := do
  Iroh.Serve.serve
  return Ix.Cli.Options.exitOk

end Ix.Cli.ServeCmd

open Ix.Cli.ServeCmd in
def serveCmd : Cli.Cmd := `[Cli|
  serve VIA runServe;
  "Start an experimental Iroh P2P server (ephemeral in-memory store; set RUST_LOG to control logging)."
]

end
