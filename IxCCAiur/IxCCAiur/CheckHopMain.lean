import IxCCAiur.HopKeyCheck

def main (argv : List String) : IO UInt32 :=
  IxCC.AiurBackend.Main.runCli argv (some IxCC.AiurBackend.HopKeyCheck.attest)
