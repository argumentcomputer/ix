import Cli
import Ix.Common
import Ix.Cli.Options
import Ix.Cli.CheckLeanCmd
import Ix.Cli.VerifyHostCmd
import Ix.Runtime.Allocator

/-! Standalone CLI entry point for the `ixck` certified kernel checker executable. -/

def VERSION : String := Ix.versionString

def ixckCmd : Cli.Cmd := `[Cli|
  ixck NOOP; [VERSION]
  "Standalone IxCK certified kernel checker and host admission verifier"

  SUBCOMMANDS:
    ixckCheckCmd;
    verifyHostCmd
]

def main (args : List String) : IO UInt32 := do
  Ix.Runtime.configureAllocator ()
  Ix.Cli.Options.runCli ixckCmd args
