module
public import Cli
public import Ix.Iroh.Serve

/-! # `ix serve`: Iroh Storage Server CLI

Starts an Iroh byte storage server (`Ix.Iroh.Serve`). Set `RUST_LOG` to control Rust-side
Iroh logging. -/

public section

open Iroh.Serve

-- Use the `RUST_LOG` env var to specify Iroh log level in Rust
def runServe (_p : Cli.Parsed) : IO UInt32 := do
  serve
  return 0

def serveCmd : Cli.Cmd := `[Cli|
  serve VIA runServe;
  "Start an Iroh byte storage server"
]

end
