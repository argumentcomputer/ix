import Cli
import Ix.Common
import Ix.Cli.Options
import Ix.Cli.CheckLeanCmd
import Ix.Cli.VerifyHostCmd

/-! Standalone CLI entry point for the `ixck` certified kernel checker executable. -/

def VERSION : String := Ix.versionString

def ixckCmd : Cli.Cmd := `[Cli|
  ixck NOOP; [VERSION]
  "Standalone IxCK certified kernel checker and host admission verifier"

  SUBCOMMANDS:
    ixckCheckCmd;
    verifyHostCmd
]

def main (args : List String) : IO UInt32 :=
  Ix.Cli.Options.runCli ixckCmd args
