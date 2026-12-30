/-
  Thin `IxVersion` / `Ix.TagRegistry` wrapper and re-export of `Cryptix.B2M16`.
  Retires duplicate `B2M16` hashing/tree logic while keeping every existing
  `Ix.Address.B2M16.*` caller API intact.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Cryptix.B2M16

set_option autoImplicit false

@[expose] public section

namespace Ix.Address.B2M16

export Cryptix.B2M16 (
  chunkSize outboardHeaderSize nodePairSize chunkCount chunkLen
  largestPow2LtAux leftSplit expectedOutboardSize leafSalt nodeSalt
  hashLeaf hashNode hashSubtree root verifySubtreeAt verifySingleChunk
  chunkSize_eq chunkCount_boundaries leftSplit_boundaries
  leafSalt_size nodeSalt_size expectedOutboardSize_small
)

/-- Compute the `B2M16` root and pre-order `E9 08` outboard for `bytes`,
encoding `ver : IxVersion` as the 2-byte version header. -/
def hashAndOutboard (bytes : ByteArray) (ver : IxVersion := IxVersion.current) :
    Cryptix.CertiBlake2b.Digest64 × ByteArray :=
  Cryptix.B2M16.hashAndOutboard bytes ver.toBytes

/-- Structured fail-closed error for `B2M16` outboard & chunk verification. -/
inductive VerifyError where
  | headerError (err : TagRegistry.HeaderError)
  | wrongTag (actual : TagRegistry.ObjectTag)
  | outboardTruncated (needed actual : Nat)
  | outboardLengthMismatch (expected actual : Nat)
  | outboardTrailingBytes (consumed total : Nat)
  | dataLengthMismatch (expected actual : Nat)
  | chunkLengthMismatch (chunkIdx expected actual : Nat)
  | nodeHashMismatch (chunkStart count : Nat)
  | leafHashMismatch (chunkIdx : Nat)
  | byteLenOverflow (byteLen : Nat)
  deriving BEq, DecidableEq, Repr

/-- Parse and validate an `E9 08` outboard header (`[0xE9, 0x08, major, minor] || byte_len:u64_le`).
Rejects `0xFF.*` dev versions, non-matching versions, wrong tags, and mismatched outboard sizes. -/
def parseOutboardHeader (outboard : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except VerifyError (IxVersion × Nat) := do
  if outboard.size < outboardHeaderSize then
    throw (.outboardTruncated outboardHeaderSize outboard.size)
  match TagRegistry.peekHeader outboard (allowTestOnly := false) (maxMinor? := maxMinor?) with
  | .error e => throw (.headerError e)
  | .ok h =>
    if h.tag != .b2m16Outboard then
      throw (.wrongTag h.tag)
    let ver := h.version?.getD IxVersion.current
    let len := (Cryptix.CertiBlake2b.word64 outboard 4).toNat
    let expected := expectedOutboardSize len
    if outboard.size != expected then
      throw (.outboardLengthMismatch expected outboard.size)
    return (ver, len)

def mapVerifyError : Cryptix.B2M16.VerifyError → VerifyError
  | .headerError _ => .outboardTruncated outboardHeaderSize 0
  | .wrongTag _ _ => .wrongTag .b2m16Outboard
  | .outboardTruncated needed actual => .outboardTruncated needed actual
  | .outboardLengthMismatch expected actual => .outboardLengthMismatch expected actual
  | .outboardTrailingBytes consumed total => .outboardTrailingBytes consumed total
  | .dataLengthMismatch expected actual => .dataLengthMismatch expected actual
  | .chunkLengthMismatch idx expected actual => .chunkLengthMismatch idx expected actual
  | .nodeHashMismatch start count => .nodeHashMismatch start count
  | .leafHashMismatch idx => .leafHashMismatch idx
  | .byteLenOverflow len => .byteLenOverflow len

/-- Verify `bytes` chunk-by-chunk against `expectedRoot` and an `E9 08` `outboard`. -/
def verifyWithOutboard (expectedRoot : Cryptix.CertiBlake2b.Digest64) (outboard bytes : ByteArray)
    (maxMinor? : Option UInt8 := none) : Except VerifyError Unit := do
  let (_, declaredLen) ← parseOutboardHeader outboard maxMinor?
  if bytes.size != declaredLen then
    throw (.dataLengthMismatch declaredLen bytes.size)
  let n := chunkCount declaredLen
  let consumed ← match Cryptix.B2M16.verifySubtreeAt expectedRoot outboard outboardHeaderSize
      bytes declaredLen 0 n true (n + 1) with
    | .ok c => pure c
    | .error e => throw (mapVerifyError e)
  if consumed != outboard.size then
    throw (.outboardTrailingBytes consumed outboard.size)

end Ix.Address.B2M16
