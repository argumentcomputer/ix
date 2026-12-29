import IxDE.Console.Cli

set_option autoImplicit false

def main (args : List String) : IO UInt32 :=
  IxDE.Console.Cli.runCli args
