import Aiur.Tiling.PeriodicCompose
import Aiur.Tiling.Bridge

namespace Ix.Cert.ProgramBridge.Tiling2Layout

open Aiur.Tiling
open Aiur.Tiling.Periodic

/-- Match a serialized public claim template to the checked layout's entry bus. -/
def checkRequestTemplate {F : Type} [Field F] [DecidableEq F] (S : Sharded F)
    (entryId payload width : Nat) (rows : Array (Array Nat)) : Bool :=
  decide (width = S.width ∧ (rows.size = 1 ↔ payload < S.width)) &&
    if rows.size = 1 then
      match S.buses.lookup ((Bridge.CALL : F), (entryId : F)) with
      | none => false
      | some (code, lane) =>
        let row := rows.getD 0 #[]
        decide (row.getD 0 0 = code ∧ row.size = (if lane then 4 else S.width))
    else
      decide (∀ i : Fin rows.size,
        S.buses.lookup ((Bridge.CALL : F), chunkSub false (entryId : F) i.val) =
          some (rows[i].getD 0 0, false) ∧ rows[i].getD 1 0 = 0)

end Ix.Cert.ProgramBridge.Tiling2Layout
