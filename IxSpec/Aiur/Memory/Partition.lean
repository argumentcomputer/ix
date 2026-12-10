import Aiur.Algebra
import Aiur.Wire

namespace Aiur

/-- Physical ROM words have no nominal tag. The payload length is its chip's
static width; addresses are local to that width. Only active rows occur here.
The STARK's lookup balance and field-capacity bounds remain adapter obligations. -/
structure WidthROM (F : Type) where
  entries : List (F × List F)

namespace WidthROM

/-- The same width and address must always supply the same words. -/
def Valid (rom : WidthROM F) : Prop :=
  ∀ a ∈ rom.entries, ∀ b ∈ rom.entries,
    a.1 = b.1 → a.2.length = b.2.length → a.2 = b.2

/-- Expand raw words into their static typed views for the existing compiler
model. This is a proof construction, not witness data or runtime validation.
Unused views may have invalid tags; the provenance theorem needs only the view
originating from the corresponding well-typed store. -/
def toWireROM (rom : WidthROM F) (decls : Declarations) (types : List Ty) : WireROM F :=
  ⟨rom.entries.flatMap fun (address, words) =>
    (types.filter fun type => (decls.layout type).toOption.map Layout.width == some words.length).map
      (fun type => (address, ⟨type, words⟩))⟩

/-- Reference construction: each width enumerates its own addresses. -/
def ofBuckets (widths : List Nat) (rows : Nat → List (List F)) (encode : Nat → F) : WidthROM F :=
  ⟨widths.flatMap fun width =>
    List.ofFn (fun i : Fin (rows width).length => (encode i, (rows width)[i]))⟩

end WidthROM
end Aiur
