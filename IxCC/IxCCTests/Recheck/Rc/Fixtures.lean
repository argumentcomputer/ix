import IxCC.Recheck.Produce
import IxCCTests.Src.Support
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson

set_option autoImplicit false
namespace IxCCTests.Recheck.Rc.Fixtures
open IxCC Lean System

def fixtureRoot : FilePath := "fixtures/rc/real-source"
def roots : List String := ["reverseList", "reverseRepeated", "sharedReverse"]

def verify : IO Unit := do
  let result ← IO.Process.output {
    cmd := "sha256sum", args := #["--status", "--check", (fixtureRoot / "manifest.sha256").toString] }
  unless result.exitCode == 0 do throw (IO.userError "RC input/oracle fixture identity changed")

def source (root : String) : IO Recheck.Input := do
  let ixe := fixtureRoot / "anonymous.ixe"
  let bytes ← IO.FS.readBinFile ixe
  let specs ← IxCCTests.Src.rootSpecsFor ixe ["IxCCTests.Own.H0." ++ root]
  IO.ofExcept ((Recheck.ingressAuto bytes specs).mapError (·.message))

end IxCCTests.Recheck.Rc.Fixtures
