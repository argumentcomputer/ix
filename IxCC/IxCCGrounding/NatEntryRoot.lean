import IxCC.Ground.Pipeline
import IxCCGrounding.NatEntryStmt

/-!
# The `Nat` library entries' grounding in every model (`IxCCGrounding.NatEntryRoot`)

The production checker `Correct.groundNatEntries` (`IxCC.Ground.Pipeline`) decides `Bool`'s
basis by `boolBasisPB`, a copy of `boolBasisB` equal to it by definition (`boolBasisPB_eq`).
-/

namespace IxCC.Grounding

open Ix.Kernel

theorem boolBasisPB_eq (env : KEnv) : boolBasisPB env = boolBasisB env := rfl

end IxCC.Grounding
