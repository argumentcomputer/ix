module

public import IxCK.Kernel.Admission
public import IxCK.Kernel.Ixon.PreludeStored
public import IxCK.Kernel.Frontend.PrepareStored

@[expose] public section

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef Evidences Key ReducibilityHint RoleTable)
open Ix.Kernel.Reader

/-- Prepare decoded records for the uniform installer. A duplicate first member is
reported by key because the ambiguity can span multiple records. -/
def prepareStoredStream (hash : ByteArray → Address) (t : RoleTable)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint := fun _ => none) :
    Except (Error ⊕ Key .anon) (Evidences .anon × Array (Frontend.WithStored .anon)) :=
  match preludeForWithStored (md := .anon) t with
  | .error why => .error (.inl (.prelude why))
  | .ok (pre, pinned) =>
    match readStreamBareWithStored hash t pre constants blobs hint with
    | .error e => .error (.inl e)
    | .ok (ev, ds, input) =>
      match Frontend.preparePreludeWithStored pre.ix pinned ds input with
      | .error key => .error (.inr key)
      | .ok pairs => .ok (ev, pairs)

end Ix.Kernel.Admission
