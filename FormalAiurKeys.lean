module

/-! The committed pins of the certified formal Aiur programs,
`tools/formal-aiur.keys`, and the committed certified-build provenance pin of
the default compiled IxVM (`IxVM-C`), `tools/ixvm-c.pin.json`, embedded when
this module is built. The module is the only one of the `FormalAiurKeys`
library, whose `needs` names both pin files, so Lake rebuilds it, and
everything importing it, whenever either file changes. `Ix.Cli.FormalKeys`
parses and checks the pins. -/

public section
namespace Ix.FormalAiurKeys

/-- The text of `tools/formal-aiur.keys`. -/
def text : String := include_str "tools/formal-aiur.keys"

/-- The text of `tools/ixvm-c.pin.json`. -/
def ixvmCPinText : String := include_str "tools/ixvm-c.pin.json"

/-- The text of `tools/frontend.certified-bindings.json`. -/
def frontendAllowlistText : String := include_str "tools/frontend.certified-bindings.json"

end Ix.FormalAiurKeys
