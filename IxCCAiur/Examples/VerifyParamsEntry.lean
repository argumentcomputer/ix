import IxCCAiur.IxVM.PureVerify

/-! # A selected-root fixture for the seven-field parameter reader

Each keyed channel carries its own marker byte. All eight public words enter the expected key.
-/

namespace IxCCAiur.Examples.VerifyParamsEntry

open IxVM IxVM.Wire

private def marker (b : Nat) : ByteList := .cons b .nil

private def keyedMarker (key : DigestWords) (b : Nat) : List (DigestWords × ByteList) → Bool
  | [(k, value)] => digestWordsEq k key && byteListEq value (marker b)
  | _ => false

private def keyedTag (key : DigestWords) : List (DigestWords × Nat) → Bool
  | [(k, value)] => digestWordsEq k key && value == 5
  | _ => false

def check (p : VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let key : DigestWords := ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
  if byteListEq p.claim (marker 0) && keyedMarker key 1 p.consts &&
      keyedMarker key 2 p.blobs && keyedMarker key 3 p.roles && keyedMarker key 4 p.trees &&
      keyedTag key p.hints && keyedMarker key 6 p.advice then 1 else 0

private def inputs (key : DigestWords) : VerifyParams :=
  ⟨marker 0, [(key, marker 1)], [(key, marker 2)], [(key, marker 3)], [(key, marker 4)],
    [(key, 5)], [(key, marker 6)]⟩

private def words : DigestWords := ⟨0, 1, 2, 3, 4, 5, 6, 4294967295⟩

#guard check (inputs words) 0 1 2 3 4 5 6 4294967295 == 1
#guard check (inputs words) 0 1 2 3 4 5 6 4294967294 == 0
#guard check { inputs words with roles := [(words, marker 2)] } 0 1 2 3 4 5 6 4294967295 == 0

end IxCCAiur.Examples.VerifyParamsEntry
