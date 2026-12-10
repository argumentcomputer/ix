import Aiur.Wire
import Aiur.Typecheck
import Aiur.Memory

namespace Aiur

/-- Decode the prover's table once for the whole derivation. Unused malformed cells are omitted. -/
def WireROM.decode [NatCast F] [Zero F] [DecidableEq F] (decls : Declarations)
    (rom : WireROM F) : ROM F :=
  ⟨rom.entries.filterMap (fun cell => (cell.2.decode decls).map (fun value => (cell.1, value)))⟩

end Aiur
