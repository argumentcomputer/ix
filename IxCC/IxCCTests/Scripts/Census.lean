import IxCC.Tools.Census

open Lean IxCC.Ixon IxCC.Tools.Check IxCC.Tools.Census

/-- Addresses named by a `corpus.json` manifest (or legacy sidecar), when `--names` is given. -/
def namesFile (path fixture : Option String) : IO (Std.HashMap IxCC.Ixon.Address String) := do
  let some path := path | return {}
  IxCC.Tools.Census.names (← readJson path) fixture

def main (args : List String) : IO UInt32 := cli "census failed" do
  let path :: rest := args
    | throw (IO.userError "usage: census ENV.ixe [--names corpus.json] [--fixture NAME] [--out census.json]")
  let args ← checked (parseArgs ["--names", "--fixture", "--out"] rest)
  let report := IxCC.Tools.Census.report (← IO.FS.readBinFile path)
    (← namesFile (optional args "--names") (optional args "--fixture"))
  let text := report.pretty ++ "\n"
  match optional args "--out" with
  | some out => IO.FS.writeFile out text
  | none => IO.print text
  IO.eprintln s!"census: {(report.getObjValD "constants").compress} constants; \
    reached {(report.getObjValD "reached").compress}; rejected {(report.getObjValD "rejected_at").compress}"
