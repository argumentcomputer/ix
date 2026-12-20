module

public import IxCK.Kernel.Ixon.Prelude

@[expose] public section

namespace Ix.Kernel.Reader

open Ix.Kernel (Mode BlockRecords RoleTable)

/-- Keep the committed prelude's stored records from the same pass as its declarations.
A stream's recursor index can shadow a fallback family, so it cannot reconstruct them. -/
def readPreludeWithStored (t : RoleTable) (records : Array (Address × Ixon.Constant))
    (extra : Array (Address × Ixon.Constant) := #[]) (extraBlobs : List (Address × ByteArray) := []) :
    Except String (Prelude md × List (CName md × BlockRecords md)) :=
  let cx := contextOf t records [] extra extraBlobs
  match readRecordsWithStored cx {} records with
  | .ok (state, decls, stored) => pure (⟨records, extra, extraBlobs, ⟨decls⟩, state⟩, stored)
  | .error (e, i) => throw s!"prelude record {i}: {e}"

/-- Check the prelude shape and fallback recursors before using its stored records. -/
def preludeForWithStored (t : RoleTable) :
    Except String (Prelude md × List (CName md × BlockRecords md)) := do
  let pair ← readPreludeWithStored (md := md) t (← preludeRecords) (← evidenceRecords) (← evidenceBlobs)
  checkPreludeShape pair.1
  checkFallbackRecursors pair.1
  pure pair

end Ix.Kernel.Reader
