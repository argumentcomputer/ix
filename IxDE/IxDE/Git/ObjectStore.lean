import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.AgentM.Wire
import IxDE.Wiki.Wire
import IxDE.Server.Unix
import IxDE.Git.Plumbing
import IxDE.Git.B2M16Stream

/-!
# `IxDE.Git.ObjectStore` — Class-Based 3B Git-Diet, `152 B` `E9 03` `IXPT v1.0`, & Sharded `2+2+124` CAS

Implements the embedded `refs/ix/store/v1.0/objects` (`2+2+124` sharded `64 B` `B2M16` CAS):
1. **Class-Based 3B Git-Diet (`shouldInlineObject`, closing `P2-12`):**
   - `InlineProofsPolicy`: `.anchored` (default) | `.all` | `.none`
   - `INLINE_METADATA_MAX_BYTES = 65536` (`64 KiB`), `INLINE_MILESTONE_PROOF_MAX_BYTES = 614400` (`600 KiB`)
   - Enforces `isCertiWhirHeader` (`F9 04`/`F9 05` + production `IxVersion`) on `anchoredMilestoneProof`
     (under BOTH `anchored` and `all`) and on `ephemeralProof` > `64 KiB` under `all`, so NO
     non-`CertiWHIR` blob > `64 KiB` is EVER inlined under ANY policy (`P2-12` closed!).
   - `buildCache` and `heavyBlob` ALWAYS emit `152 B` `E9 03` `IXPT v1.0` pointers.
2. **Exact `152 B` `E9 03` `IXPT v1.0` binary pointer codec (`IxPtrV10`):**
   Bit-exact layout matching `crates/ixde-git/src/object_store.rs`:
   `[0xE9, 0x03, major, minor] || kind:u8 || class:u8 || [0,0] || b2m16_root[64] ||
    outboard_addr[64] || byte_len:u64_le || chunk_size:u32_le(16384) || hint_count:u32_le || hints`
   Fails closed on bad tag, `0xFF.*` dev version, unknown kind/class, non-zero reserved bytes,
   wrong `chunkSize`, truncation, invalid UTF-8, or trailing bytes.
3. **Local `IxStore v10` hydration (`LocalV10Hydrator`):**
   Atomic tmp+rename persistence under `<storeDir>/v10/<b0>/<b1>/<b2>/<122-hex>` and chunk-by-chunk
   streaming hydration through `B2M16Stream`.
4. **Fail-Closed Sharded `2+2+124` Object Store Reads & Writes:**
   - Enforces `cat-file -s <= INLINE_MILESTONE_PROOF_MAX_BYTES` BEFORE reading inline blob body.
   - Verifies `Address.b2m16Pure bytes == addr` on EVERY inline read AND `record.b2m16Root == addr`
     + streaming `B2M16` verification on EVERY `.ixptr`-hydrated read.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git

open Ix
open IxDE.AgentM.Wire
open IxDE.Wiki.Wire

/-! ## 1. Constants & Class-Based 3B Git-Diet Policy (`P2-12` Closed) -/

/-- Canonical Git ref holding the `2+2+124` sharded `64 B` `B2M16` object store tree. -/
def OBJECTS_REF : String := "refs/ix/store/v1.0/objects"

/-- Maximum inline byte length for metadata, op-logs, `PreIxon` decls, and small receipts (`64 KiB`). -/
def INLINE_METADATA_MAX_BYTES : Nat := 65536

/-- Universal hard inline ceiling for milestone `CertiWHIR` (`F9 04`/`F9 05`) proofs (`600 KiB`). -/
def INLINE_MILESTONE_PROOF_MAX_BYTES : Nat := 614400

/-- Exact base byte length of a canonical `E9 03` `IXPT v1.0` pointer with zero hints (`152 B`). -/
def IXPT_V10_BASE_LEN : Nat := 152

/-- Maximum optimistic CAS union retry attempts on `refs/ix/store/v1.0/objects`. -/
def MAX_OBJECT_PUT_ATTEMPTS : Nat := 64

/-- Maximum `.ixptr` pointer blob size checked via `cat-file -s` before reading (`64 KiB`). -/
def MAX_IXPTR_BLOB_BYTES : Nat := 65536

/-- Default maximum payload byte size accepted during `IXPT v1.0` hydration (`256 MiB`, `P1-5`). -/
def DEFAULT_MAX_HYDRATE_BYTES : Nat := 256 * 1024 * 1024

/-- Maximum `E9 08` outboard byte size accepted before reading (`64 MiB`, `P1-6`). -/
def MAX_OUTBOARD_BYTES : Nat := 64 * 1024 * 1024

/-- Suffix appended to the 124-hex leaf filename for `IXPT v1.0` pointer entries. -/
def IXPTR_SUFFIX : String := ".ixptr"

/-- Class-Based 3B Git-Diet inlining knob (`--inline-proofs=anchored|all|none`). -/
inductive InlineProofsPolicy where
  | anchored
  | all
  | none
  deriving BEq, DecidableEq, Repr

instance : Inhabited InlineProofsPolicy := ⟨.anchored⟩

namespace InlineProofsPolicy

def asStr : InlineProofsPolicy → String
  | .anchored => "anchored"
  | .all => "all"
  | .none => "none"

def ofStr? : String → Option InlineProofsPolicy
  | "anchored" => some .anchored
  | "all" => some .all
  | "none" => some .none
  | _ => Option.none

end InlineProofsPolicy

/-- Semantic Git-Diet class deciding inline vs. `152 B` `E9 03` `IXPT v1.0` pointer placement. -/
inductive ObjectClass where
  | metadata               -- 0
  | smallReceipt           -- 1
  | anchoredMilestoneProof -- 2
  | ephemeralProof         -- 3
  | heavyBlob              -- 4
  | buildCache             -- 5
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ObjectClass

def toU8 : ObjectClass → UInt8
  | .metadata               => 0
  | .smallReceipt           => 1
  | .anchoredMilestoneProof => 2
  | .ephemeralProof         => 3
  | .heavyBlob              => 4
  | .buildCache             => 5

def ofU8? : UInt8 → Option ObjectClass
  | 0 => some .metadata
  | 1 => some .smallReceipt
  | 2 => some .anchoredMilestoneProof
  | 3 => some .ephemeralProof
  | 4 => some .heavyBlob
  | 5 => some .buildCache
  | _ => Option.none

def ofStr? : String → Option ObjectClass
  | "metadata" => some .metadata
  | "small-receipt" | "small_receipt" => some .smallReceipt
  | "anchored-milestone-proof" | "anchored_milestone_proof" | "milestone" => some .anchoredMilestoneProof
  | "ephemeral-proof" | "ephemeral_proof" | "ephemeral" => some .ephemeralProof
  | "heavy-blob" | "heavy_blob" | "heavy" => some .heavyBlob
  | "build-cache" | "build_cache" | "cache" => some .buildCache
  | _ => Option.none

theorem ofU8_toU8 (c : ObjectClass) : ofU8? c.toU8 = some c := by
  cases c <;> rfl

end ObjectClass

/-- Semantic object kind tag inside `IXPT v1.0` (`0..8`). -/
inductive ObjectKind where
  | raw            -- 0
  | constant       -- 1
  | blob           -- 2
  | claim          -- 3
  | assumptionTree -- 4
  | proof          -- 5
  | env            -- 6
  | preIxon        -- 7
  | cache          -- 8
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ObjectKind

def toU8 : ObjectKind → UInt8
  | .raw            => 0
  | .constant       => 1
  | .blob           => 2
  | .claim          => 3
  | .assumptionTree => 4
  | .proof          => 5
  | .env            => 6
  | .preIxon        => 7
  | .cache          => 8

def ofU8? : UInt8 → Option ObjectKind
  | 0 => some .raw
  | 1 => some .constant
  | 2 => some .blob
  | 3 => some .claim
  | 4 => some .assumptionTree
  | 5 => some .proof
  | 6 => some .env
  | 7 => some .preIxon
  | 8 => some .cache
  | _ => Option.none

def ofStr? : String → Option ObjectKind
  | "raw" => some .raw
  | "constant" => some .constant
  | "blob" => some .blob
  | "claim" => some .claim
  | "assumption-tree" | "assumption_tree" => some .assumptionTree
  | "proof" => some .proof
  | "env" => some .env
  | "pre-ixon" | "pre_ixon" => some .preIxon
  | "cache" => some .cache
  | _ => Option.none

theorem ofU8_toU8 (k : ObjectKind) : ofU8? k.toU8 = some k := by
  cases k <;> rfl

end ObjectKind

/-- **Class-Based 3B Git-Diet decision rule (`P2-12` closed):**
    Returns `true` iff `bytes` may be stored inline in `refs/ix/store/v1.0/objects`, or `false`
    iff it MUST be emitted as a `152 B` `E9 03` `IXPT v1.0` pointer to `IxStore v10`.

    - Hard universal ceiling: anything `> 600 KiB` (`614,400 B`) is NEVER inlined.
    - `buildCache` and `heavyBlob` are NEVER inlined under any policy.
    - `metadata` and `smallReceipt` inline iff `<= 64 KiB`.
    - `anchoredMilestoneProof` requires a valid production `CertiWHIR` header (`F9 04`/`F9 05`
      + production `IxVersion`) under BOTH `anchored` and `all` (`P2-12` closed!), and is
      never inlined under `none`.
    - `ephemeralProof` is never inlined under `anchored` or `none`; under `all`, blobs
      `> 64 KiB` also require a valid production `CertiWHIR` header (`P2-12` closed!). -/
def shouldInlineObject (policy : InlineProofsPolicy) (cls : ObjectClass) (bytes : ByteArray) : Bool :=
  let len := bytes.size
  if len > INLINE_MILESTONE_PROOF_MAX_BYTES then
    false
  else
    match cls with
    | .buildCache | .heavyBlob => false
    | .metadata | .smallReceipt => len ≤ INLINE_METADATA_MAX_BYTES
    | .anchoredMilestoneProof =>
      match policy with
      | .anchored | .all => IxDE.Wiki.Wire.isCertiWhirHeader bytes
      | .none => false
    | .ephemeralProof =>
      match policy with
      | .anchored | .none => false
      | .all => len ≤ INLINE_METADATA_MAX_BYTES || IxDE.Wiki.Wire.isCertiWhirHeader bytes

/-! ## 2. Exact `152 B` `E9 03` `IXPT v1.0` Binary Pointer Codec (`IxPtrV10`) -/

/-- Canonical **`152 B` `E9 03` `IXPT v1.0`** pointer record stored at
    `<b0>/<b1>/<124-hex>.ixptr` under `refs/ix/store/v1.0/objects`. -/
structure IxPtrV10 where
  version      : IxVersion := IxVersion.current
  objectKind   : ObjectKind := .raw
  objectClass  : ObjectClass := .heavyBlob
  b2m16Root    : Address
  outboardAddr : Address
  byteLen      : UInt64
  chunkSize    : UInt32 := B2M16_CHUNK_SIZE_U32
  fetchHints   : List String := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxPtrV10

/-- Structural validity predicate for a canonical `IxPtrV10` pointer record. -/
def isValid (p : IxPtrV10) : Bool :=
  (IxVersion.validateProduction p.version).isOk &&
  p.chunkSize == B2M16_CHUNK_SIZE_U32 &&
  p.b2m16Root.hash.size == 64 &&
  p.outboardAddr.hash.size == 64 &&
  p.fetchHints.length < UInt32.size &&
  p.fetchHints.all (fun h => h.toUTF8.size < UInt32.size)

/-- Validate structural invariants of `p`, returning `GitError.invalidPointer` fail-closed. -/
def validate (p : IxPtrV10) : Except GitError Unit := do
  match IxVersion.validateProduction p.version with
  | .error ve => throw (.invalidPointer ve.toMessage)
  | .ok _ => pure ()
  if p.chunkSize != B2M16_CHUNK_SIZE_U32 then
    throw (.invalidPointer s!"unsupported IXPT v1.0 chunk_size {p.chunkSize} (expected {B2M16_CHUNK_SIZE_U32})")
  if p.b2m16Root.hash.size != 64 then
    throw (.invalidPointer s!"invalid b2m16_root byte width {p.b2m16Root.hash.size} (expected 64)")
  if p.outboardAddr.hash.size != 64 then
    throw (.invalidPointer s!"invalid outboard_addr byte width {p.outboardAddr.hash.size} (expected 64)")
  if p.fetchHints.length ≥ UInt32.size then
    throw (.invalidPointer "too many fetch_hints in IXPT v1.0 record")
  for h in p.fetchHints do
    if h.toUTF8.size ≥ UInt32.size then
      throw (.invalidPointer "fetch_hint exceeds u32::MAX bytes")

/-- Construct a validated `E9 03` `IXPT v1.0` pointer from a `GeneratedOutboard`. -/
def fromOutboard (ob : GeneratedOutboard) (objectKind : ObjectKind) (objectClass : ObjectClass)
    (fetchHints : List String := []) : Except GitError IxPtrV10 := do
  let rec_ : IxPtrV10 := {
    version := IxVersion.current
    objectKind
    objectClass
    b2m16Root := ob.b2m16Root
    outboardAddr := ob.outboardAddr
    byteLen := ob.byteLen
    chunkSize := B2M16_CHUNK_SIZE_U32
    fetchHints
  }
  rec_.validate
  return rec_

/-- Raw canonical byte list layout of `IxPtrV10` (exact `152` bytes when `fetchHints = []`). -/
def encodeRawBytes (p : IxPtrV10) : List UInt8 :=
  [0xE9, 0x03, p.version.major, p.version.minor,
   p.objectKind.toU8, p.objectClass.toU8, 0x00, 0x00] ++
  encAddr64 p.b2m16Root ++
  encAddr64 p.outboardAddr ++
  encU64LE p.byteLen ++
  encGitU32LE p.chunkSize ++
  encGitList encGitStr p.fetchHints

/-- Encode `p` into canonical `E9 03` `IXPT v1.0` binary format (exact `152 B` with zero hints). -/
def encode (p : IxPtrV10) : Except GitError ByteArray := do
  p.validate
  return ByteArray.mk p.encodeRawBytes.toArray

/-- Decode canonical `E9 03` `IXPT v1.0` bytes from a byte list, failing closed on bad tag,
    dev/mismatched `IxVersion`, unknown kind/class, non-zero reserved bytes, wrong `chunkSize`,
    truncation, invalid UTF-8 hints, or trailing bytes. -/
def decodeRawBytes (bs : List UInt8) : Except GitError IxPtrV10 :=
  if bs.length < IXPT_V10_BASE_LEN then
    .error (.invalidPointer s!"truncated IXPT v1.0 header ({bs.length} < 152 bytes)")
  else
    match bs with
    | b0 :: b1 :: maj :: min :: kindB :: classB :: rsv0 :: rsv1 :: rest =>
      if b0 != 0xE9 || b1 != 0x03 then
        .error (.invalidPointer s!"invalid IXPT v1.0 tag [{b0}, {b1}] (expected [0xE9, 0x03])")
      else
        match IxVersion.validateProduction ⟨maj, min⟩ with
        | .error ve => .error (.invalidPointer ve.toMessage)
        | .ok ver =>
          match ObjectKind.ofU8? kindB with
          | Option.none => .error (.invalidPointer s!"unknown IXPT v1.0 object_kind {kindB}")
          | some objectKind =>
            match ObjectClass.ofU8? classB with
            | Option.none => .error (.invalidPointer s!"unknown IXPT v1.0 object_class {classB}")
            | some objectClass =>
              if rsv0 != 0 || rsv1 != 0 then
                .error (.invalidPointer "non-zero reserved bytes in IXPT v1.0 header")
              else
                match decAddr64 rest with
                | Option.none => .error (.invalidPointer "truncated b2m16_root")
                | some (b2m16Root, r1) =>
                  match decAddr64 r1 with
                  | Option.none => .error (.invalidPointer "truncated outboard_addr")
                  | some (outboardAddr, r2) =>
                    match decU64LE r2 with
                    | Option.none => .error (.invalidPointer "truncated byte_len")
                    | some (byteLen, r3) =>
                      match decGitU32LE r3 with
                      | Option.none => .error (.invalidPointer "truncated chunk_size")
                      | some (chunkSize, r4) =>
                        if chunkSize != B2M16_CHUNK_SIZE_U32 then
                          .error (.invalidPointer
                            s!"unsupported IXPT v1.0 chunk_size {chunkSize} (expected {B2M16_CHUNK_SIZE_U32})")
                        else
                          match decGitList decGitStr r4 with
                          | Option.none => .error (.invalidPointer "truncated or non-UTF-8 fetch_hints")
                          | some (fetchHints, trailing) =>
                            if !trailing.isEmpty then
                              .error (.invalidPointer
                                s!"trailing bytes after IXPT v1.0 record ({trailing.length} bytes)")
                            else
                              .ok {
                                version := ver
                                objectKind
                                objectClass
                                b2m16Root
                                outboardAddr
                                byteLen
                                chunkSize
                                fetchHints
                              }
    | _ => .error (.invalidPointer "truncated IXPT v1.0 header (< 152 bytes)")

/-- Decode canonical `E9 03` `IXPT v1.0` `ByteArray` fail-closed. -/
def decode (bytes : ByteArray) : Except GitError IxPtrV10 :=
  decodeRawBytes bytes.data.toList

end IxPtrV10

/-! ## 3. StoredObject, Batch Items, Outcomes, & `2+2+124` Sharding -/

/-- Entry stored under `refs/ix/store/v1.0/objects` for a `64 B` `B2M16` address. -/
inductive StoredObject where
  | inline (bytes : ByteArray)
  | pointer (record : IxPtrV10)
  deriving Repr

/-- Input item for `objectPutBatch`. -/
structure ObjectPutItem where
  bytes      : ByteArray
  kind       : ObjectKind := .raw
  cls        : ObjectClass := .metadata
  fetchHints : List String := []
  deriving Repr, Inhabited

/-- Outcome returned per item inserted into `refs/ix/store/v1.0/objects`. -/
inductive PutObjectOutcome where
  | inline (address : Address) (blobOid : GitOid)
  | pointer (address : Address) (pointerBlobOid : GitOid)
            (record : IxPtrV10) (outboard : GeneratedOutboard)
  deriving Repr

namespace PutObjectOutcome

def address : PutObjectOutcome → Address
  | .inline addr _ => addr
  | .pointer addr _ _ _ => addr

def isPointer : PutObjectOutcome → Bool
  | .inline _ _ => false
  | .pointer _ _ _ _ => true

end PutObjectOutcome

/-- Split a `64 B` `B2M16` `Address` into `(aa, bb, restInline, restPtr)` for the
    `2+2+124` sharded tree under `refs/ix/store/v1.0/objects`. -/
def shardParts (addr : Address) : String × String × String × String :=
  let hex := hex128OfAddr addr
  let s := hex.toSlice
  let aa := (s.take 2).toString
  let bb := (s.drop 2 |>.take 2).toString
  let restInline := (s.drop 4).toString
  let restPtr := restInline ++ IXPTR_SUFFIX
  (aa, bb, restInline, restPtr)

/-! ## 4. `ObjectHydrator` & Local `IxStore v10` Hydration (`LocalV10Hydrator`) -/

/-- Chunk/outboard provider interface for hydrating `IXPT v1.0` pointers through
    fail-closed `16 KiB` `B2M16` streaming verification. -/
structure ObjectHydrator where
  fetchOutboard : IxPtrV10 → IO (Except GitError ByteArray)
  fetchChunk    : IxPtrV10 → Nat → IO (Except GitError ByteArray)

/-- Hardened atomic crash-safe file publication (`P2-4`, `P2-6`):
    - Refuses to write through or replace an existing symlink at `path` (`Unix.isSymlink`).
    - Creates temp file exclusively with `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`
      (mode `0600`) using PID + 128-bit OS CSPRNG nonce (`Unix.csprngHex 16`) and `fsync(tmp)`.
    - Atomically renames `tmp` → `path` (cleaning up `tmp` on error) and `fsync`s parent dir! -/
def atomicPublishFileNoFollow (path : System.FilePath) (bytes : ByteArray) :
    IO (Except GitError Unit) := do
  let work : IO Unit := do
    if ← IxDE.Server.Unix.isSymlink path.toString then
      throw <| IO.userError s!"refusing to publish file onto symlink '{path}'"
    if let some parent := path.parent then
      if !(← parent.pathExists) then
        IO.FS.createDirAll parent
    let pid ← IO.Process.getPID
    let nonce ← IxDE.Server.Unix.csprngHex 16
    let tmp := System.FilePath.mk s!"{path}.tmp.{pid}.{nonce}"
    IxDE.Server.Unix.writeFileExcl tmp.toString bytes
    try
      if ← IxDE.Server.Unix.isSymlink path.toString then
        throw <| IO.userError s!"refusing to rename onto symlink '{path}'"
      IO.FS.rename tmp path
    catch e =>
      try IO.FS.removeFile tmp catch _ => pure ()
      throw e
    if let some parent := path.parent then
      IxDE.Server.Unix.syncPath parent.toString
  match ← work.toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error (.ioError s!"atomic publish {path}: {e}")

private def atomicPublishFile (path : System.FilePath) (bytes : ByteArray) :
    IO (Except GitError Unit) :=
  atomicPublishFileNoFollow path bytes

/-- Local `IxStore v10` hydrator storing/reading raw payloads and `E9 08` outboards under
    `<storeDir>/v10/<b0>/<b1>/<b2>/<122-hex>` (matching `Ix/Store.lean` layout). -/
structure LocalV10Hydrator where
  storeDir : System.FilePath
  deriving Repr, Inhabited

namespace LocalV10Hydrator

/-- Compute exact `IxStore v10` sharded path `<storeDir>/v10/<b0>/<b1>/<b2>/<122-hex>`. -/
def objectPath (h : LocalV10Hydrator) (addr : Address) : System.FilePath :=
  let hex := hex128OfAddr addr
  let s := hex.toSlice
  let b0 := (s.take 2).toString
  let b1 := (s.drop 2 |>.take 2).toString
  let b2 := (s.drop 4 |>.take 2).toString
  let rest := (s.drop 6).toString
  h.storeDir / "v10" / b0 / b1 / b2 / rest

/-- Atomically write `bytes` into `<storeDir>/v10/<b0>/<b1>/<b2>/<122-hex>`. -/
def writeV10At (h : LocalV10Hydrator) (addr : Address) (bytes : ByteArray) :
    IO (Except GitError Unit) :=
  atomicPublishFile (h.objectPath addr) bytes

/-- Strictly read raw bytes from `<storeDir>/v10/<b0>/<b1>/<b2>/<122-hex>` (`P1-6`):
    enforces `O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC`, `fstat` `S_ISREG` (rejecting symlinks,
    FIFOs, directories, devices), optional exact `expectedSize?`, and `maxBytes` cap BEFORE reading! -/
def readV10 (h : LocalV10Hydrator) (addr : Address)
    (expectedSize? : Option Nat := Option.none)
    (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) : IO (Except GitError ByteArray) := do
  let p := h.objectPath addr
  match ← p.symlinkMetadata.toBaseIO with
  | .error _ => return .error (.objectNotFound addr)
  | .ok md =>
    if md.type == .symlink then
      return .error (.ioError s!"refusing symlink in IxStore v10 object {p}")
    if md.type != .file then
      return .error (.ioError s!"refusing non-regular file in IxStore v10 object {p}")
  let expU64 : UInt64 := match expectedSize? with
    | some n => UInt64.ofNat n
    | Option.none => 0xFFFFFFFFFFFFFFFF
  match ← (IxDE.Server.Unix.readFileStrict p.toString expU64 (UInt64.ofNat maxBytes)).toBaseIO with
  | .ok bs => return .ok bs
  | .error e => return .error (.ioError s!"reading IxStore v10 object {p}: {e}")

/-- Strictly read ONLY the exact `[chunkIdx * 16 KiB, ...)` chunk byte range via `pread` (`P1-6`):
    eliminates O(N²) full-file re-reads, enforces `O_NOFOLLOW | O_NONBLOCK | S_ISREG`,
    and verifies exact file size `== ptr.byteLen` AND `≤ maxBytes` BEFORE reading! -/
def readV10Chunk (h : LocalV10Hydrator) (ptr : IxPtrV10) (chunkIdx : Nat)
    (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) : IO (Except GitError ByteArray) := do
  let totalLen := ptr.byteLen.toNat
  if totalLen > maxBytes then
    return .error (.invalidPointer s!"IXPT v1.0 byte_len {ptr.byteLen} exceeds maxBytes cap {maxBytes}")
  let totalChunks := Ix.Address.B2M16.chunkCount totalLen
  if chunkIdx ≥ totalChunks then
    return .error (.b2m16VerificationFailed ptr.b2m16Root chunkIdx
      "chunk index out of range in IxStore v10 object")
  let p := h.objectPath ptr.b2m16Root
  match ← p.symlinkMetadata.toBaseIO with
  | .error _ => return .error (.objectNotFound ptr.b2m16Root)
  | .ok md =>
    if md.type == .symlink then
      return .error (.ioError s!"refusing symlink in IxStore v10 object {p}")
    if md.type != .file then
      return .error (.ioError s!"refusing non-regular file in IxStore v10 object {p}")
  let offset := chunkIdx * B2M16_CHUNK_SIZE
  let len := Ix.Address.B2M16.chunkLen totalLen chunkIdx
  match ← (IxDE.Server.Unix.readFileRangeStrict p.toString
      (UInt64.ofNat offset) (UInt64.ofNat len) ptr.byteLen (UInt64.ofNat maxBytes)).toBaseIO with
  | .ok chunk => return .ok chunk
  | .error e =>
    return .error (.ioError s!"reading IxStore v10 chunk #{chunkIdx} from {p}: {e}")

/-- Atomically persist both raw payload bytes and their `E9 08` outboard into `IxStore v10`. -/
def persistPayloadAndOutboard (h : LocalV10Hydrator) (bytes : ByteArray)
    (ob : GeneratedOutboard) : IO (Except GitError Unit) := do
  match ← h.writeV10At ob.b2m16Root bytes with
  | .error e => return .error e
  | .ok () => h.writeV10At ob.outboardAddr ob.outboardBytes

/-- Convert `LocalV10Hydrator` into a strictly O(N) streaming `ObjectHydrator` (`P1-6`):
    - `fetchOutboard` enforces exact `expectedOutboardSize ptr.byteLen` + `O_NOFOLLOW`/`S_ISREG`
    - `fetchChunk` uses `pread` on ONLY the exact `<= 16 KiB` byte slice (ZERO full-file re-reads!) -/
def toHydrator (h : LocalV10Hydrator) (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) : ObjectHydrator := {
  fetchOutboard := fun ptr => do
    let totalLen := ptr.byteLen.toNat
    if totalLen > maxBytes then
      return .error (.invalidPointer s!"IXPT v1.0 byte_len {ptr.byteLen} exceeds maxBytes cap {maxBytes}")
    let expObSize := Ix.Address.B2M16.expectedOutboardSize totalLen
    if expObSize > MAX_OUTBOARD_BYTES then
      return .error (.invalidPointer s!"expected E9 08 outboard size {expObSize} exceeds cap {MAX_OUTBOARD_BYTES}")
    h.readV10 ptr.outboardAddr (some expObSize) MAX_OUTBOARD_BYTES
  fetchChunk := fun ptr chunkIdx => h.readV10Chunk ptr chunkIdx maxBytes
}

end LocalV10Hydrator

private def mapStreamErr (addr : Address) (e : B2m16StreamError) : GitError :=
  match e with
  | .outboardAddrMismatch exp act =>
    .integrityMismatch exp (hex128OfAddr exp) (hex128OfAddr act)
  | other =>
    .b2m16VerificationFailed addr other.chunkIndex other.toMessage

/-- Hydrate `ptr` chunk-by-chunk, enforcing `ptr.validate` and `ptr.byteLen ≤ maxBytes` (`P1-5`)
    BEFORE fetching anything, and invoking `onVerifiedChunk` STRICTLY AFTER fail-closed
    `16 KiB` `B2M16` verification succeeds at each chunk index! -/
def hydrateStream (ptr : IxPtrV10) (hydrator : ObjectHydrator)
    (onVerifiedChunk : Nat → ByteArray → IO (Except GitError Unit))
    (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) :
    IO (Except GitError Unit) := do
  match ptr.validate with
  | .error e => return .error e
  | .ok () => pure ()
  if ptr.byteLen.toNat > maxBytes then
    return .error (.invalidPointer
      s!"IXPT v1.0 byte_len {ptr.byteLen} exceeds max hydration cap ({maxBytes} bytes)")
  match ← hydrator.fetchOutboard ptr with
  | .error e => return .error e
  | .ok outboardBytes =>
    let verified ←
      match VerifiedB2m16Outboard.verifyNew ptr.b2m16Root ptr.outboardAddr ptr.byteLen.toNat outboardBytes with
      | .ok v => pure v
      | .error e => return .error (mapStreamErr ptr.b2m16Root e)
    let totalChunks := verified.numChunks
    let mut stream := verified.intoStreamVerifier
    for chunkIdx in [0:totalChunks] do
      match ← hydrator.fetchChunk ptr chunkIdx with
      | .error e => return .error e
      | .ok chunk =>
        match stream.verifyNextChunk chunk with
        | .error e => return .error (mapStreamErr ptr.b2m16Root e)
        | .ok stream' =>
          stream := stream'
          match ← onVerifiedChunk chunkIdx chunk with
          | .error e => return .error e
          | .ok () => pure ()
    match stream.finish with
    | .ok () => return .ok ()
    | .error e => return .error (mapStreamErr ptr.b2m16Root e)

private def concatVerifiedChunks (chunks : Array ByteArray) (totalBytes : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity totalBytes
  for c in chunks do
    out := out ++ c
  return out

/-- Hydrate `ptr` completely into memory (`P1-5`):
    - Enforces `ptr.validate` and `ptr.byteLen ≤ maxBytes` BEFORE any fetch or allocation.
    - NEVER pre-allocates `ptr.byteLen.toNat` bytes before outboard & chunk verification!
    - Accumulates ONLY chunks that pass `B2M16Stream` verification incrementally, and
      concatenates them once `stream.finish` succeeds. -/
def hydrateVerified (ptr : IxPtrV10) (hydrator : ObjectHydrator)
    (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) :
    IO (Except GitError ByteArray) := do
  match ptr.validate with
  | .error e => return .error e
  | .ok () => pure ()
  if ptr.byteLen.toNat > maxBytes then
    return .error (.invalidPointer
      s!"IXPT v1.0 byte_len {ptr.byteLen} exceeds max hydration cap ({maxBytes} bytes)")
  let chunksRef ← IO.mkRef (#[] : Array ByteArray)
  let totalRef ← IO.mkRef (0 : Nat)
  match ← hydrateStream ptr hydrator (fun _idx chunk => do
    let prevTotal ← totalRef.get
    let nextTotal := prevTotal + chunk.size
    if nextTotal > maxBytes then
      return .error (.invalidPointer
        s!"hydrated byte count {nextTotal} exceeds max hydration cap ({maxBytes} bytes)")
    totalRef.set nextTotal
    chunksRef.modify (fun cs => cs.push chunk)
    return .ok ()) maxBytes with
  | .error e => return .error e
  | .ok () =>
    let chunks ← chunksRef.get
    let total ← totalRef.get
    return .ok (concatVerifiedChunks chunks total)

/-! ## 5. Sharded `2+2+124` Object Store Operations (`refs/ix/store/v1.0/objects`) -/

private inductive RawLeafEntry where
  | inline (oid : GitOid)
  | pointer (oid : GitOid)

private inductive PreparedEntry where
  | inline (bytes : ByteArray) (blobOid : GitOid)
  | pointer (record : IxPtrV10) (pointerBlobOid : GitOid)

private def lookupAtTree (repo : GitRepo) (rootTree : GitOid) (addr : Address) :
    IO (Except GitError (Option RawLeafEntry)) := do
  let (aa, bb, restInline, restPtr) := shardParts addr
  let rootEntries ← match ← lsTree repo rootTree with
    | .ok es => pure es
    | .error e => return .error e
  let some midEntry := findTreeEntry rootEntries aa
    | return .ok Option.none
  if midEntry.mode != .tree then
    return .error (.corruptRepository s!"first shard '{aa}' for {hex128OfAddr addr} is not a tree")
  let midEntries ← match ← lsTree repo midEntry.oid with
    | .ok es => pure es
    | .error e => return .error e
  let some leafEntry := findTreeEntry midEntries bb
    | return .ok Option.none
  if leafEntry.mode != .tree then
    return .error (.corruptRepository s!"second shard '{bb}' for {hex128OfAddr addr} is not a tree")
  let leafEntries ← match ← lsTree repo leafEntry.oid with
    | .ok es => pure es
    | .error e => return .error e
  match findTreeEntry leafEntries restInline, findTreeEntry leafEntries restPtr with
  | some _, some _ =>
    return .error (.corruptRepository s!"object {hex128OfAddr addr} has both inline and .ixptr entries")
  | some e, Option.none =>
    if e.mode != .blob then
      return .error (.corruptRepository s!"inline entry for {hex128OfAddr addr} is not a blob")
    return .ok (some (.inline e.oid))
  | Option.none, some e =>
    if e.mode != .blob then
      return .error (.corruptRepository s!"pointer entry for {hex128OfAddr addr} is not a blob")
    return .ok (some (.pointer e.oid))
  | Option.none, Option.none =>
    return .ok Option.none

/-- Enforce `INLINE_MILESTONE_PROOF_MAX_BYTES` via `cat-file -s` AND bounded `readBlob` (`P2-3`),
    enforce read-side `P2-12` (`> 64 KiB` inline blob MUST carry a valid production `CertiWHIR`
    header, `P2-5`), and verify `Address.b2m16Pure bytes == addr` fail-closed. -/
private def readAndVerifyInline (repo : GitRepo) (addr : Address) (blobOid : GitOid) :
    IO (Except GitError ByteArray) := do
  let sz ← match ← blobSize repo blobOid with
    | .ok n => pure n
    | .error e => return .error e
  if sz > INLINE_MILESTONE_PROOF_MAX_BYTES then
    return .error (.corruptRepository
      s!"inline blob {hex128OfAddr addr} has {sz} bytes exceeding {INLINE_MILESTONE_PROOF_MAX_BYTES} hard ceiling")
  let bytes ← match ← readBlob repo blobOid (some INLINE_MILESTONE_PROOF_MAX_BYTES) with
    | .ok bs => pure bs
    | .error e => return .error e
  if bytes.size > INLINE_METADATA_MAX_BYTES && !IxDE.Wiki.Wire.isCertiWhirHeader bytes then
    return .error (.corruptRepository
      s!"inline blob {hex128OfAddr addr} ({bytes.size} bytes > 64 KiB) violates Git-Diet policy (non-CertiWHIR header)")
  let actual := Address.b2m16Pure bytes
  if actual != addr then
    return .error (.integrityMismatch addr (hex128OfAddr addr) (hex128OfAddr actual))
  return .ok bytes

/-- Enforce size bound via `cat-file -s` + bounded `readBlob`, decode `E9 03` `IXPT v1.0`,
    and verify `b2m16Root == addr`. -/
private def readAndVerifyPointer (repo : GitRepo) (addr : Address) (blobOid : GitOid) :
    IO (Except GitError IxPtrV10) := do
  let sz ← match ← blobSize repo blobOid with
    | .ok n => pure n
    | .error e => return .error e
  if sz > MAX_IXPTR_BLOB_BYTES then
    return .error (.invalidPointer
      s!"pointer blob {hex128OfAddr addr} has {sz} bytes exceeding {MAX_IXPTR_BLOB_BYTES}")
  let bytes ← match ← readBlob repo blobOid (some MAX_IXPTR_BLOB_BYTES) with
    | .ok bs => pure bs
    | .error e => return .error e
  match IxPtrV10.decode bytes with
  | .error e => return .error e
  | .ok rec_ =>
    if rec_.b2m16Root != addr then
      return .error (.integrityMismatch addr (hex128OfAddr addr) (hex128OfAddr rec_.b2m16Root))
    return .ok rec_

private def subtreeOrEmpty (repo : GitRepo) (parentEntries : List TreeEntry) (name : String) :
    IO (Except GitError (List TreeEntry)) := do
  match findTreeEntry parentEntries name with
  | Option.none => return .ok []
  | some e =>
    if e.mode != .tree then
      return .error (.corruptRepository s!"object store shard '{name}' is not a tree")
    lsTree repo e.oid

private def buildObjectUnion (repo : GitRepo) (tip? : Option GitOid)
    (pending : List (Address × PreparedEntry)) : IO (Except GitError (Option GitOid)) := do
  let mut rootEntries ← match tip? with
    | Option.none => pure []
    | some commitOid =>
      match ← readCommit repo commitOid with
      | .error e => return .error e
      | .ok info =>
        match ← lsTree repo info.tree with
        | .error e => return .error e
        | .ok es => pure es

  let mut changed := false
  for (addr, entry) in pending do
    let (aa, bb, restInline, restPtr) := shardParts addr
    let midEntries ← match ← subtreeOrEmpty repo rootEntries aa with
      | .ok es => pure es
      | .error e => return .error e
    let leafEntries ← match ← subtreeOrEmpty repo midEntries bb with
      | .ok es => pure es
      | .error e => return .error e
    let mut newLeafEntries := leafEntries
    let mut leafChanged := false
    match entry with
    | .inline bytes blobOid =>
      if (findTreeEntry leafEntries restPtr).isSome then
        return .error (.corruptRepository
          s!"object {hex128OfAddr addr} has conflicting .ixptr entry for inline put")
      match findTreeEntry leafEntries restInline with
      | some existing =>
        if existing.mode != .blob then
          return .error (.corruptRepository s!"object {hex128OfAddr addr} tree entry is not a blob")
        match ← readAndVerifyInline repo addr existing.oid with
        | .error e => return .error e
        | .ok existingBytes =>
          if existingBytes.data != bytes.data then
            return .error (.integrityMismatch addr (hex128OfAddr addr) "existing inline blob differs")
      | Option.none =>
        newLeafEntries := upsertTreeEntry leafEntries { mode := .blob, name := restInline, oid := blobOid }
        leafChanged := true
    | .pointer rec_ pointerBlobOid =>
      if (findTreeEntry leafEntries restInline).isSome then
        return .error (.corruptRepository
          s!"object {hex128OfAddr addr} has conflicting inline entry for pointer put")
      match findTreeEntry leafEntries restPtr with
      | some existing =>
        if existing.mode != .blob then
          return .error (.corruptRepository s!"pointer {hex128OfAddr addr} tree entry is not a blob")
        match ← readAndVerifyPointer repo addr existing.oid with
        | .error e => return .error e
        | .ok existingPtr =>
          if existingPtr.outboardAddr != rec_.outboardAddr || existingPtr.byteLen != rec_.byteLen then
            return .error (.integrityMismatch addr (hex128OfAddr rec_.outboardAddr)
              (hex128OfAddr existingPtr.outboardAddr))
      | Option.none =>
        newLeafEntries := upsertTreeEntry leafEntries { mode := .blob, name := restPtr, oid := pointerBlobOid }
        leafChanged := true

    if leafChanged then
      let leafOid ← match ← mkTree repo newLeafEntries with
        | .ok oid => pure oid
        | .error e => return .error e
      let newMidEntries := upsertTreeEntry midEntries { mode := .tree, name := bb, oid := leafOid }
      let midOid ← match ← mkTree repo newMidEntries with
        | .ok oid => pure oid
        | .error e => return .error e
      rootEntries := upsertTreeEntry rootEntries { mode := .tree, name := aa, oid := midOid }
      changed := true

  if !changed then
    return .ok Option.none
  match ← mkTree repo rootEntries with
  | .ok rootOid => return .ok (some rootOid)
  | .error e => return .error e

private def allPendingReachable (repo : GitRepo)
    (pending : List (Address × PreparedEntry)) : IO (Except GitError Bool) := do
  let tip? ← match ← readRef repo OBJECTS_REF with
    | .ok r => pure r
    | .error e => return .error e
  let some tip := tip?
    | return .ok false
  let rootTree ← match ← readCommit repo tip with
    | .ok info => pure info.tree
    | .error e => return .error e
  for (addr, entry) in pending do
    match ← lookupAtTree repo rootTree addr with
    | .error e => return .error e
    | .ok Option.none => return .ok false
    | .ok (some (.inline oid)) =>
      match entry with
      | .inline bytes _ =>
        match ← readAndVerifyInline repo addr oid with
        | .error e => return .error e
        | .ok actual =>
          if actual.data != bytes.data then
            return .error (.integrityMismatch addr (hex128OfAddr addr) "content differs")
      | .pointer _ _ =>
        return .error (.corruptRepository s!"conflicting inline/pointer entry for {hex128OfAddr addr}")
    | .ok (some (.pointer oid)) =>
      match entry with
      | .pointer rec_ _ =>
        match ← readAndVerifyPointer repo addr oid with
        | .error e => return .error e
        | .ok existing =>
          if existing.outboardAddr != rec_.outboardAddr || existing.byteLen != rec_.byteLen then
            return .error (.integrityMismatch addr (hex128OfAddr rec_.outboardAddr)
              (hex128OfAddr existing.outboardAddr))
      | .inline _ _ =>
        return .error (.corruptRepository s!"conflicting inline/pointer entry for {hex128OfAddr addr}")
  return .ok true

private def commitPendingObjects (repo : GitRepo)
    (pending : List (Address × PreparedEntry)) : IO (Except GitError Unit) := do
  for _ in [0:MAX_OBJECT_PUT_ATTEMPTS] do
    let tip? ← match ← readRef repo OBJECTS_REF with
      | .ok r => pure r
      | .error e => return .error e
    let rootTree? ← match ← buildObjectUnion repo tip? pending with
      | .ok r => pure r
      | .error e => return .error e
    let some rootTree := rootTree?
      | return .ok ()
    let parents := tip?.toList
    let commitOid ← match ← commitTree repo rootTree parents
        s!"objects/v1.0: put {pending.length} object(s)" with
      | .ok oid => pure oid
      | .error e => return .error e
    match ← casRef repo OBJECTS_REF tip? commitOid with
    | .ok () => return .ok ()
    | .error (.refConflict _ _ _) =>
      match ← allPendingReachable repo pending with
      | .error e => return .error e
      | .ok true => return .ok ()
      | .ok false => pure ()
    | .error other => return .error other
  return .error (.contention MAX_OBJECT_PUT_ATTEMPTS)

/-- Atomically union a batch of objects into `refs/ix/store/v1.0/objects`, applying
    Class-Based 3B Git-Diet rules with up to 64 CAS retries. -/
def objectPutBatch (repo : GitRepo) (items : List ObjectPutItem)
    (policy : InlineProofsPolicy := .anchored) :
    IO (Except GitError (List PutObjectOutcome)) := do
  if items.isEmpty then
    return .ok []
  let mut outcomes : List PutObjectOutcome := []
  let mut pending : List (Address × PreparedEntry) := []

  for item in items do
    let addr := Address.b2m16Pure item.bytes
    let doInline := shouldInlineObject policy item.cls item.bytes
    if doInline then
      let blobOid ← match pending.find? (fun p => p.1 == addr) with
        | some (_, .inline prevBytes prevOid) =>
          if prevBytes.data != item.bytes.data then
            return .error (.integrityMismatch addr (hex128OfAddr addr) "B2M16 collision in put batch")
          pure prevOid
        | some (_, .pointer _ _) =>
          return .error (.corruptRepository s!"address {hex128OfAddr addr} mixed inline and pointer in batch")
        | Option.none =>
          match ← hashObjectWrite repo item.bytes with
          | .error e => return .error e
          | .ok oid =>
            pending := pending ++ [(addr, .inline item.bytes oid)]
            pure oid
      outcomes := outcomes ++ [.inline addr blobOid]
    else
      let ob := generateOutboard item.bytes
      let rec_ ← match IxPtrV10.fromOutboard ob item.kind item.cls item.fetchHints with
        | .ok r => pure r
        | .error e => return .error e
      let ptrBytes ← match rec_.encode with
        | .ok bs => pure bs
        | .error e => return .error e
      let ptrBlobOid ← match pending.find? (fun p => p.1 == addr) with
        | some (_, .pointer prevRec prevOid) =>
          if prevRec.outboardAddr != rec_.outboardAddr || prevRec.byteLen != rec_.byteLen then
            return .error (.corruptRepository s!"conflicting IXPT v1.0 metadata for {hex128OfAddr addr}")
          pure prevOid
        | some (_, .inline _ _) =>
          return .error (.corruptRepository s!"address {hex128OfAddr addr} mixed inline and pointer in batch")
        | Option.none =>
          match ← hashObjectWrite repo ptrBytes with
          | .error e => return .error e
          | .ok oid =>
            pending := pending ++ [(addr, .pointer rec_ oid)]
            pure oid
      outcomes := outcomes ++ [.pointer addr ptrBlobOid rec_ ob]

  match ← commitPendingObjects repo pending with
  | .error e => return .error e
  | .ok () => return .ok outcomes

/-- Insert a single payload into `refs/ix/store/v1.0/objects` under `policy`. -/
def objectPut (repo : GitRepo) (bytes : ByteArray) (kind : ObjectKind := .raw)
    (cls : ObjectClass := .metadata) (policy : InlineProofsPolicy := .anchored)
    (fetchHints : List String := []) : IO (Except GitError PutObjectOutcome) := do
  match ← objectPutBatch repo [{ bytes, kind, cls, fetchHints }] policy with
  | .error e => return .error e
  | .ok [out] => return .ok out
  | .ok _ => return .error (.corruptRepository "unexpected batch outcome count")

/-- Insert a single payload under Class-Based 3B policy AND persist raw payload + `E9 08`
    outboard into `LocalV10Hydrator` whenever an `IXPT v1.0` pointer is emitted. -/
def objectPutWithStore (repo : GitRepo) (bytes : ByteArray) (kind : ObjectKind)
    (cls : ObjectClass) (store : LocalV10Hydrator)
    (policy : InlineProofsPolicy := .anchored) (fetchHints : List String := []) :
    IO (Except GitError PutObjectOutcome) := do
  match ← objectPut repo bytes kind cls policy fetchHints with
  | .error e => return .error e
  | .ok out =>
    match out with
    | .pointer _ _ _ ob =>
      match ← store.persistPayloadAndOutboard bytes ob with
      | .error e => return .error e
      | .ok () => return .ok out
    | .inline _ _ => return .ok out

/-- Publish pre-built `IxPtrV10` pointer records directly into `refs/ix/store/v1.0/objects`,
    failing closed on conflicting duplicate `b2m16Root` entries (`P2-5`). -/
def objectPutPointers (repo : GitRepo) (pointers : List IxPtrV10) :
    IO (Except GitError (List GitOid)) := do
  if pointers.isEmpty then
    return .ok []
  let mut oids : List GitOid := []
  let mut pending : List (Address × PreparedEntry) := []
  for ptr in pointers do
    let encoded ← match ptr.encode with
      | .ok bs => pure bs
      | .error e => return .error e
    let oid ← match pending.find? (fun p => p.1 == ptr.b2m16Root) with
      | some (_, .pointer prevPtr prevOid) =>
        if prevPtr.outboardAddr != ptr.outboardAddr || prevPtr.byteLen != ptr.byteLen ||
           prevPtr.objectKind != ptr.objectKind || prevPtr.objectClass != ptr.objectClass then
          return .error (.corruptRepository
            s!"conflicting duplicate IXPT v1.0 pointer in batch for {hex128OfAddr ptr.b2m16Root}")
        pure prevOid
      | some (_, .inline _ _) =>
        return .error (.corruptRepository
          s!"address {hex128OfAddr ptr.b2m16Root} mixed inline and pointer in batch")
      | Option.none =>
        match ← hashObjectWrite repo encoded with
        | .ok o =>
          pending := pending ++ [(ptr.b2m16Root, .pointer ptr o)]
          pure o
        | .error e => return .error e
    oids := oids ++ [oid]
  match ← commitPendingObjects repo pending with
  | .error e => return .error e
  | .ok () => return .ok oids

/-- Look up `addr` in `refs/ix/store/v1.0/objects`, verifying `cat-file -s <= 600 KiB` +
    `B2M16(blob) == addr` for inline blobs or decoding & binding the `E9 03` `IXPT v1.0` pointer. -/
def objectGetEntry (repo : GitRepo) (addr : Address) :
    IO (Except GitError (Option StoredObject)) := do
  let tip? ← match ← readRef repo OBJECTS_REF with
    | .ok r => pure r
    | .error e => return .error e
  let some tip := tip?
    | return .ok Option.none
  let rootTree ← match ← readCommit repo tip with
    | .ok info => pure info.tree
    | .error e => return .error e
  match ← lookupAtTree repo rootTree addr with
  | .error e => return .error e
  | .ok Option.none => return .ok Option.none
  | .ok (some (.inline oid)) =>
    match ← readAndVerifyInline repo addr oid with
    | .ok bytes => return .ok (some (.inline bytes))
    | .error e => return .error e
  | .ok (some (.pointer oid)) =>
    match ← readAndVerifyPointer repo addr oid with
    | .ok rec_ => return .ok (some (.pointer rec_))
    | .error e => return .error e

/-- Read and verify an inline object from `refs/ix/store/v1.0/objects`. -/
def objectGetInline (repo : GitRepo) (addr : Address) : IO (Except GitError ByteArray) := do
  match ← objectGetEntry repo addr with
  | .error e => return .error e
  | .ok (some (.inline bytes)) => return .ok bytes
  | .ok (some (.pointer _)) =>
    return .error (.invalidPointer
      s!"object {hex128OfAddr addr} is stored as IXPT v1.0 .ixptr; supply an ObjectHydrator")
  | .ok Option.none => return .error (.objectNotFound addr)

/-- Read and cryptographically verify an object, hydrating `IXPT v1.0` pointers through
    `hydrator?` with chunk-by-chunk `16 KiB` `B2M16` verification and `maxBytes` cap (`P1-5`). -/
def objectGetVerified (repo : GitRepo) (addr : Address)
    (hydrator? : Option ObjectHydrator := Option.none)
    (maxBytes : Nat := DEFAULT_MAX_HYDRATE_BYTES) : IO (Except GitError ByteArray) := do
  match ← objectGetEntry repo addr with
  | .error e => return .error e
  | .ok (some (.inline bytes)) => return .ok bytes
  | .ok (some (.pointer ptr)) =>
    match hydrator? with
    | Option.none =>
      return .error (.invalidPointer
        s!"object {hex128OfAddr addr} is an IXPT v1.0 pointer and requires an ObjectHydrator")
    | some hydrator => hydrateVerified ptr hydrator maxBytes
  | .ok Option.none => return .error (.objectNotFound addr)

/-- Return `true` iff `addr` is present (inline or `.ixptr`) and passes integrity verification. -/
def objectHas (repo : GitRepo) (addr : Address) : IO (Except GitError Bool) := do
  match ← objectGetEntry repo addr with
  | .error e => return .error e
  | .ok someObj => return .ok someObj.isSome

/-- Return `(blobOid, isPointer)` for `addr` in `refs/ix/store/v1.0/objects`. -/
def objectGitBlobInfo (repo : GitRepo) (addr : Address) :
    IO (Except GitError (Option (GitOid × Bool))) := do
  let tip? ← match ← readRef repo OBJECTS_REF with
    | .ok r => pure r
    | .error e => return .error e
  let some tip := tip?
    | return .ok Option.none
  let rootTree ← match ← readCommit repo tip with
    | .ok info => pure info.tree
    | .error e => return .error e
  match ← lookupAtTree repo rootTree addr with
  | .error e => return .error e
  | .ok Option.none => return .ok Option.none
  | .ok (some (.inline oid)) => return .ok (some (oid, false))
  | .ok (some (.pointer oid)) => return .ok (some (oid, true))

/-- Return the subset of `addrs` absent from `refs/ix/store/v1.0/objects`. -/
def missingObjects (repo : GitRepo) (addrs : List Address) :
    IO (Except GitError (List Address)) := do
  let tip? ← match ← readRef repo OBJECTS_REF with
    | .ok r => pure r
    | .error e => return .error e
  let some tip := tip?
    | return .ok addrs
  let rootTree ← match ← readCommit repo tip with
    | .ok info => pure info.tree
    | .error e => return .error e
  let mut missing : List Address := []
  for addr in addrs do
    match ← lookupAtTree repo rootTree addr with
    | .error e => return .error e
    | .ok Option.none => missing := missing ++ [addr]
    | .ok (some _) => pure ()
  return .ok missing

end IxDE.Git
