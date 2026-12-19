module
public import Ix.Aggr.Verification
public import Ix.Store

/-! # Proof-Compression Common Helpers & FFI (`Ix.Cli.Compression`)

Shared proof-wrapper reading (`readProof`, `readProofInput`), legacy pairing envelope
detection and refusal (`isCompressed`, `refuse`), claim-statement checks (`checkClaim`),
Aztec Ignition SRS pin verification (`checkIgnitionSrs`), and GPU memory release before
compression (`releaseGpuMemory`). -/

public section
namespace Ix.Cli.Compression

/-- Check that the serialized root statement `statement` belongs to `claim`. -/
@[extern "rs_compression_check_claim"]
opaque checkClaim (claim statement : @& ByteArray) : IO Unit

/-- Check that the file at `path` is the released gnark-format Aztec Ignition
SRS, by its pinned SHA-256. -/
@[extern "rs_compression_check_ignition_srs"]
opaque checkIgnitionSrs (path : @& String) : IO Unit

/-- Return the GPU memory this process's Aiur prover retains between proofs to
the driver, so the compression that follows starts with the whole device. -/
@[extern "rs_compression_release_gpu_memory"]
opaque releaseGpuMemory : IO Unit

/-- Why a KZG/SNARK compression request without a stage manifest fails: the
Aiur compression stages are the only KZG/SNARK path, and no released manifest
ships with `ix`. -/
def stagesRequired : String :=
  "KZG/SNARK compression runs through the Aiur compression stages and no released stage \
  manifest is bundled yet: pass --aiur-stages MANIFEST --aiur-stages-digest PIN \
  (or the --aiur-gl / --aiur-chain flags), or use `ix compress` (`--mode stark` / \
  `--mode stark-zk`) for an Endpoint 1 STARK"

-- Reserve the family prefix, including unknown versions, so they fail closed.
def isCompressed (proof : ByteArray) : Bool :=
  proof.extract 0 5 == "IXCMP".toUTF8 || proof.extract 0 4 == "IXBN".toUTF8 ||
    proof.extract 0 5 == "IXACG".toUTF8 || proof.extract 0 6 == "IXAUCH".toUTF8

/-- Refuse the compressed proof `proof` stored at `addr` where no verifier for
it is configured: recursive-KZG proofs (`IXCMP…`, `IXBN…`) have no verifier,
and Aiur `CompressGL`/chain proofs verify only under the `--aiur-gl` /
`--aiur-chain` flags of `ix verify --aggregate`. -/
def refuse (addr : Address) (proof : ByteArray) : IO Unit :=
  if proof.extract 0 5 == "IXCMP".toUTF8 || proof.extract 0 4 == "IXBN".toUTF8 then
    throw <| IO.userError s!"compressed proof {addr} is a recursive-KZG proof (IXCMP/IXBN), \
      which is no longer supported; compress the aggregate root again with `ix compress --mode stark` \
      or `--mode stark-zk`"
  else
    throw <| IO.userError s!"Aiur compressed proof {addr} is a legacy pairing proof and verifies \
      only with `ix legacy verify --backend ixvm-a --aggregate` and the --aiur-gl or --aiur-chain \
      flags it was produced with"

/-- Limit proof input before parsing. Operators with larger proofs can raise
the default explicitly. Invalid settings fail closed. -/
def proofByteLimit : IO Nat := do
  let some raw ← IO.getEnv "IX_MAX_PROOF_BYTES" | return 192 * 1024 * 1024
  let some n := raw.toNat? | throw (IO.userError "IX_MAX_PROOF_BYTES must be a positive integer")
  if n == 0 then throw (IO.userError "IX_MAX_PROOF_BYTES must be positive")
  return n

/-- Check size before allocation and bound every read on the open handle,
including short reads, input streams and files that grow after the stat. -/
def readProofFile (path : System.FilePath) (limit? : Option Nat := none) : IO ByteArray := do
  let limit ← match limit? with
    | some n => pure n
    | none => proofByteLimit
  let tooLarge := IO.userError s!"{path} exceeds the proof input limit of {limit} bytes (IX_MAX_PROOF_BYTES)"
  if (← path.metadata).byteSize.toNat > limit then throw tooLarge
  IO.FS.withFile path .read fun handle => do
    let mut data := ByteArray.empty
    repeat
      let chunk ← handle.read (min (1024 * 1024) (limit - data.size + 1)).toUSize
      if chunk.isEmpty then break
      if data.size + chunk.size > limit then throw tooLarge
      data := data ++ chunk
    return data

def readProofBytesAt (addr : Address) : IO ByteArray := do
  readProofFile (← StoreIO.toIO (Store.storePath addr))

def readProof (addr : Address) : IO Ixon.Proof := do
  let bytes ← readProofBytesAt addr
  IO.ofExcept (Aggr.decodeAggregateWrapperAt addr bytes)

/-- A 64-character content address loads from the store; other inputs are
serialized proof-wrapper files. Prefix a hexadecimal filename with `./` to
select it as a path. File inputs do not require a store entry. -/
def readProofInput (input : String) : IO (Address × Ixon.Proof) := do
  if let some addr := Address.fromString input then
    return (addr, ← readProof addr)
  let bytes ← readProofFile input
  let addr := Address.blake3 bytes
  let wrapper ← IO.ofExcept (Aggr.decodeAggregateWrapperAt addr bytes)
  return (addr, wrapper)

end Ix.Cli.Compression
end
