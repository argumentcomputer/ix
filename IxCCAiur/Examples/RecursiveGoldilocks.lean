import IxCCAiur.Compression.StarkWire

namespace IxCCAiur.Examples.RecursiveGoldilocks

open StarkWire

private def wordsAt (base : Nat) (d : Digest32Words) : Bool :=
  d.w0 == base && d.w1 == base + 1 && d.w2 == base + 2 && d.w3 == base + 3 &&
    d.w4 == base + 4 && d.w5 == base + 5 && d.w6 == base + 6 && d.w7 == base + 7

open scoped Ix.Circuit

@[circuit_inline]
private def checkOperation (addition : Bool) (systemDigest claimsDigest : Digest32Words) (key claims proof : ByteList) : Nat :=
  let x := readLeNatAux 8 key 1 0
  let y := readLeNatAux 8 claims 1 0
  let z := readLeNatAux 8 proof 1 0
  let lifted := wordsAt 48 systemDigest
  if (wordsAt 16 systemDigest || lifted) && wordsAt 32 claimsDigest &&
      x.ok == 1 && y.ok == 1 && z.ok == 1 && decide (x.val < glPrime) &&
      decide (y.val < glPrime) && decide (z.val < glPrime) then
    -- The public selector supplies canonical words or their larger congruent representatives
    -- to the same multiplication site.
    let a := if lifted then 18446744069414584321 + x.val else x.val
    let b := if lifted then 18446744069414584321 + y.val else y.val
    glEq (if addition then glAdd a b else glMul a b) (z.val)
  else 0

private def canonicalWireWord (bs : ByteList) : Bool :=
  let v := readU64LE bs
  v.ok == 1 && glLtPBytes v.val == 1

/-- A recursive-entry multiplication of full-width words supplied on the private streams. -/
def verify (sd cd : Digest32Words) (xs ys zs : ByteList) : Nat :=
  if canonicalWireWord xs && canonicalWireWord ys && canonicalWireWord zs then
    checkOperation false sd cd xs ys zs
  else 0

/-- The addition-only ablation reads the same word and selector encoding. -/
def verifySum (sd cd : Digest32Words) (xs ys zs : ByteList) : Nat :=
  checkOperation true sd cd xs ys zs

/-- Pair the independent byte-level canonicality check with the numerical check. -/
def verifySumWire (sd cd : Digest32Words) (xs ys zs : ByteList) : Nat :=
  if canonicalWireWord xs && canonicalWireWord ys && canonicalWireWord zs then
    verifySum sd cd xs ys zs
  else 0

private def checkCase (addition : Bool) (x y z : Nat) (lifted := false) : Nat :=
  let word := fun v => u64BytesOnto (u64BytesOfNat v) .nil
  let key : Digest32Words := if lifted then ⟨48, 49, 50, 51, 52, 53, 54, 55⟩ else ⟨16, 17, 18, 19, 20, 21, 22, 23⟩
  checkOperation addition key ⟨32, 33, 34, 35, 36, 37, 38, 39⟩
    (word x) (word y) (word z)

#guard checkCase false (glPrime - 1) (glPrime - 1) 1 == 1
#guard checkCase false (glPrime - 1) (glPrime - 1) 2 == 0
#guard checkCase false glPrime 1 0 == 0
#guard checkCase false 0 1 0 == 1
#guard checkCase false 0 0 0 true == 1
#guard checkCase false (glPrime - 1) (glPrime - 1) 1 true == 1

#guard checkCase true (glPrime - 1) 1 0 == 1
#guard checkCase true (glPrime - 1) (glPrime - 1) (glPrime - 2) == 1
#guard checkCase true 0 0 0 == 1
#guard checkCase true 0 0 0 true == 1
#guard checkCase true (glPrime - 1) (glPrime - 1) (glPrime - 2) true == 1
#guard checkCase true (glPrime - 1) 1 1 == 0
#guard checkCase true glPrime 1 1 == 0

#guard canonicalWireWord (u64BytesOnto (u64BytesOfNat (glPrime - 1)) .nil)
#guard !canonicalWireWord (u64BytesOnto (u64BytesOfNat glPrime) .nil)

end IxCCAiur.Examples.RecursiveGoldilocks
