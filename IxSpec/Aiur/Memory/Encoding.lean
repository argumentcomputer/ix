import Aiur.Algebra
import Aiur.Semantics

namespace Aiur

def encodeEnv (encode : A → B) (locals : Environment F A) : Environment F B :=
  locals.map (fun (name, value) => (name, value.mapAddress encode))

/-- Encode all allocated cells into one heterogeneous finite ROM. -/
def ROM.ofHeap (heap : Heap F) (encode : Nat → F) : ROM F :=
  ⟨List.ofFn (fun i : Fin heap.length => (encode i, heap[i].mapAddress encode))⟩

def HeapCells (rom : ROM F) (encode : Nat → F) (heap : Heap F) : Prop :=
  ∀ i value, heap[i]? = some value → (encode i, value.mapAddress encode) ∈ rom.entries

end Aiur
