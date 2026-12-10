import IxCC.Src.Semantics
import IxCC.Shape.Basic

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape)

/-- One instance of a data type (the vocabulary's `DataDecl` at source constants). -/
abbrev DataDecl := IxCC.Shape.DataDecl CId

/-- A signature: the shapes each constant has at each instantiation of its levels,
and the constructors of each enumeration in index order. -/
structure Sig where
  inst : CId → Levels → Shape → Prop
  enums : CId → Option (List CId)
  datas : Nat → Option DataDecl
  words : Width → Option Nat := fun _ => none

/-- The operand shapes and the result shape of a word operation. -/
def wordArgs (w : Width) : WordOp → Option (List Shape × Shape)
  | .ofNat => some ([.nat], .word w)
  | .toNat => some ([.word w], .nat)
  | .convert w' => some ([.word w], .word w')
  | .complement => some ([.word w], .word w)
  | .neg => some ([.word w], .word w)
  | .add => some ([.word w, .word w], .word w)
  | .sub => some ([.word w, .word w], .word w)
  | .mul => some ([.word w, .word w], .word w)
  | .div => some ([.word w, .word w], .word w)
  | .mod => some ([.word w, .word w], .word w)
  | .land => some ([.word w, .word w], .word w)
  | .lor => some ([.word w, .word w], .word w)
  | .xor => some ([.word w, .word w], .word w)
  | .shiftLeft => some ([.word w, .word w], .word w)
  | .shiftRight => some ([.word w, .word w], .word w)
  | _ => none

/-- A word result names its width's entry. -/
def wordResOk (sig : Sig) : Shape → Bool
  | .word w => (sig.words w).isSome
  | _ => true

/-- The shape of a field handed to a rule: an index slot's, or irrelevant. -/
def srcShape (idx : List Shape) : FieldSrc → Shape
  | .index i => idx.getD i .irr
  | .proof => .irr

end IxCC.SrcShape
