import IxDE.IxNS.Notary

set_option autoImplicit false

def main (args : List String) : IO UInt32 :=
  IxDE.IxNS.runNotaryCli args
