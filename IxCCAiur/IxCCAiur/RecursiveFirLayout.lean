import IxCCAiur.RecursiveFirInput

/-! # Infer the FIR constructor slots for a digest and a private byte list -/

namespace IxCC.AiurBackend.RecursiveFirInput

open StructuredEntry (ByteListLayout)
open Fir.Shape (ShapeCert)
open Fir (Program)
open RecursiveEntry (Layout)
open Lower (ctorNameOf)
open TypedRep (dataName)

private def slotFor? (P : Program) (cert : ShapeCert) (id : Nat) (ctorName : String) :
    Option CtorSlot := do
  let D ← cert.data? id
  let (entry, idx) ← P.ctors.zipIdx.find? (fun (entry, idx) => ctorNameOf idx entry.key == ctorName)
  let ((_, fields), ci) ← D.ctors.zipIdx.find? (fun ((key, _), _) => key == entry.key)
  return ⟨id, idx, ci, fields⟩

/-- Match the two actual FIR parameter data types to their lowered type names before looking
up the recursive, empty and eight-word constructors. Tail storage is checked separately. -/
def resolveLayouts (P : Program) (cert : ShapeCert) (root : Fir.FunId) (d : RecursiveEntry.Layout) :
    Option (CtorSlot × BytesLayout) := do
  let .data dg :: .data dg' :: .data byteId :: _ := (cert.fn root).params | none
  guard (dg == dg' && dataName dg == d.digest.enumName && dataName byteId == d.bytes.enumName)
  let digest ← slotFor? P cert dg d.digest.mkCtor
  let n ← slotFor? P cert byteId d.bytes.nilCtor
  let c ← slotFor? P cert byteId d.bytes.consCtor
  let [h,t] := c.fields | none
  guard n.fields.isEmpty
  let list : ByteListLayout := ⟨byteId,n.index,c.index,d.bytes.nilCtor,d.bytes.consCtor⟩
  return (digest, ⟨list,n.caseIndex,c.caseIndex,h,t⟩)

end IxCC.AiurBackend.RecursiveFirInput
