import Ix.Address
import Ix.Address.B2M16
import Ix.Crypto.Blake2b512

/-!
# `IxDE.Git.B2M16Stream` — Pure Lean Streaming `16 KiB` `B2M16` + `E9 08` Outboard Codec & Verifier

Built directly on `Ix.Address.B2M16` (`hashAndOutboard`, `parseOutboardHeader`,
`verifyWithOutboard`, `hashLeaf`, `hashNode`, `chunkCount`, `chunkLen`, `leftSplit`)
and `Ix.Address`, providing:
- `GeneratedOutboard` & `generateOutboard`: computes the `64 B` `B2M16` root, pre-order
  `E9 08` outboard bytes, and `outboardAddr := Address.b2m16Pure outboardBytes`.
- `sliceChunk`: extracts chunk `chunkIndex` (`<= 16,384` bytes) from a payload.
- `VerifiedB2m16Outboard.verifyNew`: verifies `Address.b2m16Pure outboardBytes == expectedOutboardAddr`,
  validates the `E9 08` header via `Ix.Address.B2M16.parseOutboardHeader`, and binds `declaredLen == byteLen`.
- `B2m16StreamVerifier`: O(log N)-stack pre-order chunk-by-chunk verifier (`verifyNextChunk`, `finish`)
  rejecting any 1-bit flip in internal nodes or `16 KiB` leaf chunks immediately at the offending
  chunk index before the caller accepts or persists it.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git

open Ix.Address.B2M16
open Ix.Crypto.Blake2b512

/-- `B2M16` chunk size in bytes (`16 KiB`). -/
def B2M16_CHUNK_SIZE : Nat := Ix.Address.B2M16.chunkSize

/-- `B2M16` chunk size as `UInt32` (`16_384`). -/
def B2M16_CHUNK_SIZE_U32 : UInt32 := 16384

/-- Structured fail-closed errors for streaming `B2M16` outboard and chunk verification. -/
inductive B2m16StreamError where
  | outboardAddrMismatch (expected actual : Address)
  | invalidRootWidth (actual : Nat)
  | headerError (err : Ix.Address.B2M16.VerifyError)
  | declaredLengthMismatch (declared expected : Nat)
  | unexpectedExtraChunk (chunkIndex : Nat)
  | truncatedOutboard (chunkIndex needed available : Nat)
  | nodeHashMismatch (chunkIndex startChunk count : Nat)
  | chunkIndexDesync (expected actual : Nat)
  | chunkLengthMismatch (chunkIndex expected actual : Nat)
  | leafHashMismatch (chunkIndex : Nat)
  | incompleteStream (nextChunk : Nat)
  | trailingOutboardBytes (consumed total : Nat)
  | outboardFuelExhausted (chunkIndex : Nat)
  deriving BEq, DecidableEq, Repr

namespace B2m16StreamError

def chunkIndex : B2m16StreamError → Nat
  | .outboardAddrMismatch _ _ => 0
  | .invalidRootWidth _ => 0
  | .headerError _ => 0
  | .declaredLengthMismatch _ _ => 0
  | .unexpectedExtraChunk idx => idx
  | .truncatedOutboard idx _ _ => idx
  | .nodeHashMismatch idx _ _ => idx
  | .chunkIndexDesync _ actual => actual
  | .chunkLengthMismatch idx _ _ => idx
  | .leafHashMismatch idx => idx
  | .incompleteStream idx => idx
  | .trailingOutboardBytes _ _ => 0
  | .outboardFuelExhausted idx => idx

def toMessage : B2m16StreamError → String
  | .outboardAddrMismatch exp act =>
    s!"outboard B2M16 digest mismatch: expected {exp}, got {act}"
  | .invalidRootWidth actual =>
    s!"invalid B2M16 root width {actual} (expected 64 bytes)"
  | .headerError err =>
    s!"invalid E9 08 outboard header: {repr err}"
  | .declaredLengthMismatch decl exp =>
    s!"outboard declared byte_len {decl} != expected byte_len {exp}"
  | .unexpectedExtraChunk idx =>
    s!"unexpected extra chunk #{idx} past declared byte_len"
  | .truncatedOutboard idx needed avail =>
    s!"truncated E9 08 outboard at chunk #{idx}: need {needed} bytes, have {avail}"
  | .nodeHashMismatch idx start cnt =>
    s!"internal node B2M16 hash mismatch at chunk #{idx} (subtree start={start}, count={cnt})"
  | .chunkIndexDesync exp act =>
    s!"chunk index desync: expected {exp}, got {act}"
  | .chunkLengthMismatch idx exp act =>
    s!"chunk #{idx} length mismatch: expected {exp}, got {act}"
  | .leafHashMismatch idx =>
    s!"16 KiB leaf B2M16 hash mismatch at chunk #{idx}"
  | .incompleteStream nextIdx =>
    s!"stream ended at chunk #{nextIdx} before all B2M16 chunks were verified"
  | .trailingOutboardBytes consumed total =>
    s!"trailing E9 08 outboard bytes: consumed {consumed} of {total}"
  | .outboardFuelExhausted idx =>
    s!"outboard descent bound exceeded at chunk #{idx}"

end B2m16StreamError

/-- Generated `B2M16` root + pre-order `E9 08` outboard ready for `IXPT v1.0`
    pointer emission and local `IxStore v10` persistence. -/
structure GeneratedOutboard where
  b2m16Root     : Address
  outboardAddr  : Address
  byteLen       : UInt64
  outboardBytes : ByteArray
  deriving Repr, Inhabited

namespace GeneratedOutboard

def beq (a b : GeneratedOutboard) : Bool :=
  a.b2m16Root == b.b2m16Root &&
  a.outboardAddr == b.outboardAddr &&
  a.byteLen == b.byteLen &&
  a.outboardBytes.data == b.outboardBytes.data

instance : BEq GeneratedOutboard := ⟨GeneratedOutboard.beq⟩

end GeneratedOutboard

/-- Compute the `64 B` `B2M16` root and canonical pre-order `E9 08` outboard for `data`. -/
def generateOutboard (data : ByteArray) : GeneratedOutboard :=
  let (rootDigest, outboardBytes) := Ix.Address.B2M16.hashAndOutboard data
  let b2m16Root : Address := ⟨rootDigest.toBytes⟩
  let outboardAddr : Address := Address.b2m16Pure outboardBytes
  { b2m16Root
    outboardAddr
    byteLen := UInt64.ofNat data.size
    outboardBytes }

/-- Slice chunk `chunkIndex` (`<= 16,384` bytes) from `data`, returning `none` if out of range. -/
def sliceChunk (data : ByteArray) (chunkIndex : Nat) : Option ByteArray :=
  let total := Ix.Address.B2M16.chunkCount data.size
  if chunkIndex ≥ total then
    none
  else
    let start := chunkIndex * B2M16_CHUNK_SIZE
    let len := Ix.Address.B2M16.chunkLen data.size chunkIndex
    some (data.extract start (start + len))

/-- Pre-order traversal stack frame for `O(log N)` streaming `B2M16` verification. -/
structure B2m16StackFrame where
  expectedCv : Digest64
  startChunk : Nat
  count      : Nat
  isRoot     : Bool
  deriving BEq, Repr

/-- Validated `E9 08` `B2M16` outboard whose `B2M16` digest, header version, and
    exact declared byte length have been verified against the `IXPT v1.0` pointer. -/
structure VerifiedB2m16Outboard where
  b2m16Root     : Address
  rootDigest    : Digest64
  byteLen       : Nat
  outboardBytes : ByteArray
  deriving Repr

/-- Incremental `O(log N)`-stack pre-order chunk verifier for `E9 08` `B2M16` outboards.
    Rejects any 1-bit flip in internal node pairs or `16 KiB` leaf chunks immediately at the
    offending chunk index. -/
structure B2m16StreamVerifier where
  b2m16Root     : Address
  byteLen       : Nat
  outboardBytes : ByteArray
  obIdx         : Nat
  stack         : List B2m16StackFrame
  nextChunk     : Nat
  deriving Repr

namespace VerifiedB2m16Outboard

/-- Validate `outboardBytes` fail-closed against `expectedOutboardAddr` and `byteLen`
    before any payload chunk is accepted. -/
def verifyNew (b2m16Root expectedOutboardAddr : Address) (byteLen : Nat)
    (outboardBytes : ByteArray) : Except B2m16StreamError VerifiedB2m16Outboard := do
  let actualObAddr := Address.b2m16Pure outboardBytes
  if actualObAddr != expectedOutboardAddr then
    throw (.outboardAddrMismatch expectedOutboardAddr actualObAddr)
  let some rootDigest := Digest64.ofBytes? b2m16Root.hash
    | throw (.invalidRootWidth b2m16Root.hash.size)
  let (_, declaredLen) ← match Ix.Address.B2M16.parseOutboardHeader outboardBytes with
    | .ok r => .ok r
    | .error e => .error (.headerError e)
  if declaredLen != byteLen then
    throw (.declaredLengthMismatch declaredLen byteLen)
  return { b2m16Root, rootDigest, byteLen, outboardBytes }

/-- Total number of `16 KiB` chunks (`>= 1`). -/
def numChunks (v : VerifiedB2m16Outboard) : Nat :=
  Ix.Address.B2M16.chunkCount v.byteLen

/-- Initialize an `O(log N)`-stack pre-order chunk-by-chunk stream verifier. -/
def intoStreamVerifier (v : VerifiedB2m16Outboard) : B2m16StreamVerifier :=
  let n := Ix.Address.B2M16.chunkCount v.byteLen
  { b2m16Root := v.b2m16Root
    byteLen := v.byteLen
    outboardBytes := v.outboardBytes
    obIdx := Ix.Address.B2M16.outboardHeaderSize
    stack := [{ expectedCv := v.rootDigest, startChunk := 0, count := n, isRoot := true }]
    nextChunk := 0 }

end VerifiedB2m16Outboard

namespace B2m16StreamVerifier

def descendAndVerify (outboardBytes : ByteArray) (byteLen chunkIdx : Nat)
    (chunk : ByteArray) :
    Nat → Nat → List B2m16StackFrame → Except B2m16StreamError (Nat × List B2m16StackFrame)
  | 0, _, _ => .error (.outboardFuelExhausted chunkIdx)
  | fuel + 1, obIdx, stack =>
    match stack with
    | [] => .error (.unexpectedExtraChunk chunkIdx)
    | frame :: rest =>
      if frame.count > 1 then
        let endIdx := obIdx + Ix.Address.B2M16.nodePairSize
        if endIdx > outboardBytes.size then
          .error (.truncatedOutboard chunkIdx endIdx outboardBytes.size)
        else
          match Digest64.ofBytesAt? outboardBytes obIdx,
                Digest64.ofBytesAt? outboardBytes (obIdx + 64) with
          | some leftCv, some rightCv =>
            if Ix.Address.B2M16.hashNode leftCv rightCv frame.isRoot != frame.expectedCv then
              .error (.nodeHashMismatch chunkIdx frame.startChunk frame.count)
            else
              let split := Ix.Address.B2M16.leftSplit frame.count
              let rightFrame : B2m16StackFrame := {
                expectedCv := rightCv
                startChunk := frame.startChunk + split
                count := frame.count - split
                isRoot := false
              }
              let leftFrame : B2m16StackFrame := {
                expectedCv := leftCv
                startChunk := frame.startChunk
                count := split
                isRoot := false
              }
              descendAndVerify outboardBytes byteLen chunkIdx chunk fuel endIdx
                (leftFrame :: rightFrame :: rest)
          | _, _ =>
            .error (.truncatedOutboard chunkIdx endIdx outboardBytes.size)
      else
        if frame.startChunk != chunkIdx then
          .error (.chunkIndexDesync frame.startChunk chunkIdx)
        else
          let expectedLen := Ix.Address.B2M16.chunkLen byteLen chunkIdx
          if chunk.size != expectedLen then
            .error (.chunkLengthMismatch chunkIdx expectedLen chunk.size)
          else if Ix.Address.B2M16.hashLeaf chunk chunkIdx.toUInt64 frame.isRoot != frame.expectedCv then
            .error (.leafHashMismatch chunkIdx)
          else
            .ok (obIdx, rest)

/-- Verify the next sequential `16 KiB` chunk (`st.nextChunk`) against the pre-order
    `E9 08` outboard before the caller persists or consumes it. -/
def verifyNextChunk (st : B2m16StreamVerifier) (chunk : ByteArray) :
    Except B2m16StreamError B2m16StreamVerifier := do
  let remPairs := (st.outboardBytes.size - st.obIdx) / Ix.Address.B2M16.nodePairSize
  let fuel := remPairs + 2
  let (obIdx', stack') ←
    descendAndVerify st.outboardBytes st.byteLen st.nextChunk chunk fuel st.obIdx st.stack
  return { st with obIdx := obIdx', stack := stack', nextChunk := st.nextChunk + 1 }

/-- Ensure all chunks and all `E9 08` outboard bytes were consumed with zero trailers. -/
def finish (st : B2m16StreamVerifier) : Except B2m16StreamError Unit :=
  if !st.stack.isEmpty then
    .error (.incompleteStream st.nextChunk)
  else if st.obIdx != st.outboardBytes.size then
    .error (.trailingOutboardBytes st.obIdx st.outboardBytes.size)
  else
    .ok ()

end B2m16StreamVerifier

/-- Convenience wrapper verifying a complete payload against `(expectedRoot, outboard)` via
    `Ix.Address.B2M16.verifyWithOutboard`. -/
def verifyWhole (expectedRoot : Address) (outboard bytes : ByteArray) :
    Except B2m16StreamError Unit := do
  let some rootDigest := Digest64.ofBytes? expectedRoot.hash
    | throw (.invalidRootWidth expectedRoot.hash.size)
  match Ix.Address.B2M16.verifyWithOutboard rootDigest outboard bytes with
  | .ok () => .ok ()
  | .error e => .error (.headerError e)

end IxDE.Git
