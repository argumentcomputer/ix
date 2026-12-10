import Aiur.Algebra
import Aiur.Semantics
import Aiur.ROMSemantics

namespace Aiur

/-- A source location and a field address correspond through the values they contain.
    Distinct allocations may correspond to the same ROM address. -/
inductive Represents (rom : ROM F) (heap : Heap F) : SourceValue F → Value F → Prop where
  | field : Represents rom heap (.field value) (.field value)
  | tuple (items : List.Forall₂ (Represents rom heap) sources targets) :
      Represents rom heap (.tuple sources) (.tuple targets)
  | construct (items : List.Forall₂ (Represents rom heap) sources targets) :
      Represents rom heap (.construct name ctor sources) (.construct name ctor targets)
  | ptr (source : heap[location]? = some stored)
      (cell : (address, encoded) ∈ rom.entries)
      (contents : Represents rom heap stored encoded) :
      Represents rom heap (.ptr stored.type location) (.ptr encoded.type address)

variable {F : Type} {rom : ROM F} {heap larger : Heap F}

abbrev RepresentsArgs (rom : ROM F) (heap : Heap F) := List.Forall₂ (Represents rom heap)
abbrev RepresentsEnv (rom : ROM F) (heap : Heap F) :=
  List.Forall₂ (fun (s : String × SourceValue F) (t : String × Value F) =>
    s.1 = t.1 ∧ Represents rom heap s.2 t.2)

end Aiur
