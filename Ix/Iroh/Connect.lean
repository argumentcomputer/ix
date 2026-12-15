module

public import Ix.Address

public section

namespace Iroh.Connect

structure PutResponse where
  message: String
  hash: String
  deriving Inhabited

structure GetResponse where
  message: String
  hash: String
  bytes: ByteArray
  deriving Inhabited

/-- Parse `hash` as a canonical 64-character lowercase hexadecimal `Address`.
Rejects any path separators, relative segments, or non-canonical hex strings. -/
def parseCanonicalAddress (hash : String) : Except String Address :=
  match Address.fromString hash with
  | some addr =>
    if toString addr == hash then .ok addr
    else .error s!"invalid hash (expected canonical 64-character lowercase hex): {hash}"
  | none =>
    .error s!"invalid hash (expected canonical 64-character lowercase hex): {hash}"

@[never_extract, extern "rs_iroh_put"]
private opaque putBytes' : @& String → @& Array String → @& String → @& ByteArray → Except String PutResponse

def putBytes (nodeId : @& String) (addrs : @& Array String) (relayUrl : @& String) (input : @& ByteArray) : IO String := do
  match putBytes' nodeId addrs relayUrl input with
  | .ok response => return response.hash
  | .error e => throw (IO.userError e)

@[never_extract, extern "rs_iroh_get"]
private opaque getBytes' : @& String → @& Array String → @& String → @& String → Except String GetResponse

def getBytes (nodeId : @& String) (addrs : @& Array String) (relayUrl : @& String) (hash : @& String) : IO (String × ByteArray) := do
  let expectedAddr ← match parseCanonicalAddress hash with
    | .ok addr => pure addr
    | .error e => throw (IO.userError e)
  let canonicalHash := toString expectedAddr
  match getBytes' nodeId addrs relayUrl canonicalHash with
  | .ok response =>
    let actualAddr := Address.blake3 response.bytes
    if actualAddr != expectedAddr then
      throw (IO.userError s!"hash mismatch: expected {canonicalHash}, got {actualAddr}")
    return (canonicalHash, response.bytes)
  | .error e => throw (IO.userError e)

end Iroh.Connect

end
