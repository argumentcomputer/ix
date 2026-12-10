import IxCCAiur.Compression.StarkWire

namespace IxCCAiur.Examples.RecursiveEntry

open StarkWire

private def marker (byte : Nat) (stream : ByteList) : Bool :=
  match stream with
  | .cons b .nil => b == byte
  | _ => false

private def wordsAt (base : Nat) (d : Digest32Words) : Bool :=
  d.w0 == base && d.w1 == base + 1 && d.w2 == base + 2 && d.w3 == base + 3 &&
    d.w4 == base + 4 && d.w5 == base + 5 && d.w6 == base + 6 && d.w7 == base + 7

/-- Distinct values identify both public vectors and each of the three private channels. -/
def verify (systemDigest claimsDigest : Digest32Words) (key claims proof : ByteList) : Nat :=
  if wordsAt 16 systemDigest && wordsAt 32 claimsDigest && marker 1 key &&
      marker 2 claims && marker 3 proof then 1 else 0

private def keyWords : Digest32Words := ⟨16, 17, 18, 19, 20, 21, 22, 23⟩
private def claimWords : Digest32Words := ⟨32, 33, 34, 35, 36, 37, 38, 39⟩

#guard verify keyWords claimWords (.cons 1 .nil) (.cons 2 .nil) (.cons 3 .nil) == 1
#guard verify claimWords keyWords (.cons 1 .nil) (.cons 2 .nil) (.cons 3 .nil) == 0
#guard verify keyWords claimWords (.cons 3 .nil) (.cons 2 .nil) (.cons 1 .nil) == 0

end IxCCAiur.Examples.RecursiveEntry
