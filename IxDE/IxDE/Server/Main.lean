import IxDE.Server.Cli

set_option autoImplicit false

def main (args : List String) : IO UInt32 :=
  IxDE.Server.Main.runCli args
