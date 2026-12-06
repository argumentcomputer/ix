import IxCCTranslate.Gen
import IxCCAiur.Translate.Slice.Data

/-! # Specifications of the slice's pinned primitives

What the generator does not derive from a body: the pinned `Nat` primitives, each from the core's
lemma for a binary primitive and the meaning of its operation on literals. `ixcc_prims` states
one theorem `IxccSlice.hand.f` per primitive `f` present in the slice, with the constant's number
from the name table and its fact from the manifest; it also defines the relation of `Bool`. -/

ixcc_prims IxccSlice
ixcc_words IxccSlice
