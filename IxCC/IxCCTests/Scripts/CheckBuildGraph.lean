import IxCC.Tools.BuildGraph

open Lean IxCC.Tools.Check IxCC.Tools.BuildGraph

/-- Runtime suites whose `Run` failure assertions form the coverage inventory. -/
def runtimeSuites : List String := ["IxonV3", "KernelFront", "Grounding"]

def main (args : List String) : IO UInt32 := cli "build-graph check failed" do
  match args with
  | [] => check "."
  | ["--root", root] => check root
  | _ => throw (IO.userError "usage: check-build-graph [--root PATH]")
