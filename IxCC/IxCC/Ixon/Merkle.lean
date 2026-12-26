import IxCC.Ixon.Hash

/-!
# Canonical ix Merkle roots (`64 B` `MerkleV1` over `IxCC.Crypto.B2M16`)

Canonical-set Merkle construction used by ix environment and catalog roots.
Leaves are sorted lexicographically and deduplicated. In `MerkleV1` (`Ix 0.6`),
domain separation lives in the RFC 7693 `personal` parameter block
(`ix/mrk/leaf/v1\0\0` for 64-byte leaves, `ix/mrk/node/v1\0\0` for exact
single-compression 128-byte internal nodes `left[64] || right[64]`), and odd
nodes are paired with the fixed 64-byte zero sentinel.
-/

namespace IxCC.Ixon.Merkle

def leafDomain : UInt8 := 0x00
def nodeDomain : UInt8 := 0x01

/-- The empty-set root and odd-level padding value used by ix (`64 B` zero). -/
def zeroAddress : Address := Address.replicate 0

/-- Allocation-free lexicographic comparison of the 64 address bytes. -/
def compareAddress (left right : Address) : Ordering := Id.run do
  for index in [:64] do
    let leftByte := left.hash[index]!
    let rightByte := right.hash[index]!
    if leftByte < rightByte then return .lt
    if rightByte < leftByte then return .gt
  return .eq

def addressLT (left right : Address) : Bool :=
  compareAddress left right == .lt

def sortAddresses (addresses : Array Address) : Array Address :=
  addresses.qsort addressLT

/-- Collapse adjacent equal entries in an already sorted address array. -/
def dedupSorted (addresses : Array Address) : Array Address := Id.run do
  let mut result := #[]
  for address in addresses do
    match result.back? with
    | some previous =>
      if previous != address then
        result := result.push address
    | none => result := result.push address
  return result

/-- Leaf and node hashing over a generic hash function. -/
def leafHashBy (hash : ByteArray → Address) (address : Address) : Address :=
  hash (ByteArray.mk #[leafDomain] ++ address.hash)

def nodeHashBy (hash : ByteArray → Address) (left right : Address) : Address :=
  hash (ByteArray.mk #[nodeDomain] ++ left.hash ++ right.hash)

/-- `MerkleV1` single-block leaf hash (`BLAKE2b-512(ix/mrk/leaf/v1, addr[64])`). -/
def leafHashV1 (address : Address) : Address :=
  let d := IxCC.Crypto.B2M16.hashWithSaltPersonal ByteArray.empty
    IxCC.Crypto.B2M16.ixMrkLeafPersonal address.hash
  ⟨d.toBytes, IxCC.Crypto.B2M16.Digest64.toBytes_size d⟩

/-- `MerkleV1` single-compression 128-byte internal-node hash
(`BLAKE2b-512(ix/mrk/node/v1, left[64] || right[64])`). -/
def nodeHashV1 (left right : Address) : Address :=
  let d := IxCC.Crypto.B2M16.hashWithSaltPersonal ByteArray.empty
    IxCC.Crypto.B2M16.ixMrkNodePersonal (left.hash ++ right.hash)
  ⟨d.toBytes, IxCC.Crypto.B2M16.Digest64.toBytes_size d⟩

def leafHash (address : Address) : Address := leafHashV1 address

def nodeHash (left right : Address) : Address := nodeHashV1 left right

private def reduceLevelAux (node : Address → Address → Address)
    (level : Array Address) : Nat → Nat → Array Address → Array Address
  | 0, _, next => next
  | fuel + 1, index, next =>
    if index < level.size then
      let left := level[index]!
      let right := if index + 1 < level.size then
        level[index + 1]!
      else
        zeroAddress
      reduceLevelAux node level fuel (index + 2) (next.push (node left right))
    else
      next

private def reduceLevel (node : Address → Address → Address)
    (level : Array Address) : Array Address :=
  reduceLevelAux node level level.size 0 #[]

private def buildTreeAux (node : Address → Address → Address) :
    Nat → Array Address → Address
  | 0, level => level[0]!
  | fuel + 1, level =>
    if level.size > 1 then
      buildTreeAux node fuel (reduceLevel node level)
    else
      level[0]!

private def buildTree (node : Address → Address → Address)
    (initial : Array Address) : Address :=
  buildTreeAux node initial.size initial

/-- Canonical root over a set of addresses with a generic hash function. -/
def rootCanonicalBy (hash : ByteArray → Address) (addresses : Array Address) : Address :=
  let unique := dedupSorted (sortAddresses addresses)
  if unique.isEmpty then
    zeroAddress
  else if unique.size == 1 then
    leafHashBy hash unique[0]!
  else
    buildTree (nodeHashBy hash) (unique.map (leafHashBy hash))

/-- Canonical `MerkleV1` root over 64-byte `B2M16` addresses (`128 B` single-block nodes). -/
def rootCanonical (addresses : Array Address) : Address :=
  let unique := dedupSorted (sortAddresses addresses)
  if unique.isEmpty then
    zeroAddress
  else if unique.size == 1 then
    leafHashV1 unique[0]!
  else
    buildTree nodeHashV1 (unique.map leafHashV1)

end IxCC.Ixon.Merkle
