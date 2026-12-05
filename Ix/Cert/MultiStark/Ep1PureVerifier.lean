import Ix.Cert.MultiStark.PinnedProductionVerifier

/-! # Pure-Lean Endpoint 1 Transparent `IXSTARK6` Verifier (`Ix.Cert.MultiStark.Ep1PureVerifier`)

Mathlib-free, zero-FFI byte-level decoder and verifier for **transparent Release 0.5 Endpoint 1
(`--stark-128`, Protocol `v6`, `Goldilocks^3`, 32-byte `BLAKE3-256`, `FriBatching::Tensor`,
`stage_1_pinning = 1`)** `IXSTARK6\0` envelopes across all three shipped transparent formats:

1. **Plonkish `FixedRoot` (`IXSTARK6\0` v2 `B3_All` & v3 `Blake3Air`, 141-byte header)**:
   both `compact-v1` pinned payloads (`compact_codec::encode_v6_pinned`) and raw pinned
   `BatchProof` payloads.
2. **Lean-compiled Aiur FRI-tailored (`IXSTARK6\0` v3, 143-byte header, 1-hop & 2-hop)**:
   `compact-v1` pinned payloads (`compact_codec::encode_v6_pinned`).
3. **Standalone Aiur (`IXSTARK6\0` v1, 139-byte header)**:
   raw 1-shard pinned `BatchProof` payloads.

Every transparent `--stark-128` verification decodes and validates the `IXSTARK6\0` envelope
header, checks the outer verifying key (`stage_1_pinning == 1`, parameter match against header,
Release 0.5 profile floor), reconstructs canonical `CertiFri.P3.Wire.PinnedBatch` bytes from
`compact-v1` when compact encoding is used, and delegates directly to
`Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction` — which invokes the exact
formally proved **`CertiFri.Stark.Profile.verifyBytesPinned`** verifier with zero Rust FFI!

Hiding `--stark-128-zk` (`v6-zk`, `mode_tag = 2`) is strictly rejected here and routed honestly
to the Rust ZK verifier at the CLI layer (`v6-zk` hiding PCS is out of Release 0.5 formal scope).
-/

namespace Ix.Cert.MultiStark.Ep1PureVerifier

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark.PinnedVerifier

/-- 9-byte `IXSTARK6\0` envelope magic. -/
def ENVELOPE_MAGIC : ByteArray := "IXSTARK6\x00".toUTF8

/-- Fixed header lengths of the three `IXSTARK6\0` envelope schemas. -/
def V1_HEADER_LEN : Nat := 139
def PLONKISH_HEADER_LEN : Nat := 141
def AIUR_V3_HEADER_LEN : Nat := 143

/-- Required wire tags for transparent Release 0.5 Protocol `v6` (`--stark-128`). -/
def PROTOCOL_VERSION_V6 : Nat := 6
def EXTENSION_DEGREE_FP3 : Nat := 3
def MODE_STARK_128 : Nat := 1
def FRI_BATCHING_TENSOR : Nat := 1
def COMPACT_CODEC_VERSION : Nat := 1

/-- Goldilocks prime modulus `2^64 - 2^32 + 1`. -/
def GOLDILOCKS_ORDER : UInt64 := 0xFFFFFFFF00000001

/-! ## Fast Fail-Closed ByteArray Cursor & Writer -/

private structure Cursor where
  bytes : ByteArray
  pos : Nat

private def Cursor.remaining (c : Cursor) : Nat := c.bytes.size - c.pos

private def Cursor.take (c : Cursor) (n : Nat) : Except String (ByteArray × Cursor) :=
  if c.pos + n <= c.bytes.size then
    .ok (c.bytes.extract c.pos (c.pos + n), { c with pos := c.pos + n })
  else
    .error s!"ep1: unexpected EOF (need {n} bytes at offset {c.pos}, size {c.bytes.size})"

private def Cursor.readU8 (c : Cursor) : Except String (Nat × Cursor) :=
  if c.pos < c.bytes.size then
    .ok ((c.bytes.get! c.pos).toNat, { c with pos := c.pos + 1 })
  else
    .error s!"ep1: unexpected EOF reading u8 at offset {c.pos}"

private def Cursor.readU16LE (c : Cursor) : Except String (Nat × Cursor) :=
  if c.pos + 2 <= c.bytes.size then
    let b0 := (c.bytes.get! c.pos).toNat
    let b1 := (c.bytes.get! (c.pos + 1)).toNat
    .ok (b0 + 256 * b1, { c with pos := c.pos + 2 })
  else
    .error s!"ep1: unexpected EOF reading u16 at offset {c.pos}"

private def Cursor.readU32LE (c : Cursor) : Except String (Nat × Cursor) :=
  if c.pos + 4 <= c.bytes.size then
    let b0 := (c.bytes.get! c.pos).toNat
    let b1 := (c.bytes.get! (c.pos + 1)).toNat
    let b2 := (c.bytes.get! (c.pos + 2)).toNat
    let b3 := (c.bytes.get! (c.pos + 3)).toNat
    .ok (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24), { c with pos := c.pos + 4 })
  else
    .error s!"ep1: unexpected EOF reading u32 at offset {c.pos}"

private def Cursor.readU64LE (c : Cursor) : Except String (UInt64 × Cursor) :=
  if c.pos + 8 <= c.bytes.size then
    let v : UInt64 :=
      (c.bytes.get! c.pos).toUInt64 |||
      ((c.bytes.get! (c.pos + 1)).toUInt64 <<< 8) |||
      ((c.bytes.get! (c.pos + 2)).toUInt64 <<< 16) |||
      ((c.bytes.get! (c.pos + 3)).toUInt64 <<< 24) |||
      ((c.bytes.get! (c.pos + 4)).toUInt64 <<< 32) |||
      ((c.bytes.get! (c.pos + 5)).toUInt64 <<< 40) |||
      ((c.bytes.get! (c.pos + 6)).toUInt64 <<< 48) |||
      ((c.bytes.get! (c.pos + 7)).toUInt64 <<< 56)
    .ok (v, { c with pos := c.pos + 8 })
  else
    .error s!"ep1: unexpected EOF reading u64 at offset {c.pos}"

private def Cursor.readDigest32 (c : Cursor) : Except String (ByteArray × Cursor) :=
  c.take 32

private def Cursor.readCanonicalFeltBytes (c : Cursor) : Except String (ByteArray × Cursor) := do
  let (v, c') ← c.readU64LE
  if v >= GOLDILOCKS_ORDER then
    throw s!"ep1 compact-v1: noncanonical Goldilocks word {v}"
  pure (c.bytes.extract c.pos (c.pos + 8), c')

private def Cursor.readCanonicalExt3Bytes (c : Cursor) : Except String (ByteArray × Cursor) := do
  let start := c.pos
  let (v0, c1) ← c.readU64LE
  if v0 >= GOLDILOCKS_ORDER then throw s!"ep1 compact-v1: noncanonical Goldilocks word {v0}"
  let (v1, c2) ← c1.readU64LE
  if v1 >= GOLDILOCKS_ORDER then throw s!"ep1 compact-v1: noncanonical Goldilocks word {v1}"
  let (v2, c3) ← c2.readU64LE
  if v2 >= GOLDILOCKS_ORDER then throw s!"ep1 compact-v1: noncanonical Goldilocks word {v2}"
  pure (c.bytes.extract start c3.pos, c3)

/-- Validate `n` contiguous canonical Goldilocks `u64` words in-place and return the raw
`8 * n`-byte slice plus advanced cursor. -/
private def Cursor.readCanonicalFeltsSlice (c : Cursor) (n : Nat) :
    Except String (ByteArray × Cursor) := do
  let byteLen := n * 8
  if c.pos + byteLen > c.bytes.size then
    throw s!"ep1 compact-v1: unexpected EOF reading {n} Goldilocks field elements"
  let mut cur := c
  for _ in [0:n] do
    let (v, cur') ← cur.readU64LE
    if v >= GOLDILOCKS_ORDER then
      throw s!"ep1 compact-v1: noncanonical Goldilocks word {v}"
    cur := cur'
  pure (c.bytes.extract c.pos cur.pos, cur)

/-- Validate `n` contiguous canonical `GoldilocksExt3` values (`3 * n` Goldilocks words) in-place
and return the raw `24 * n`-byte slice plus advanced cursor. -/
private def Cursor.readCanonicalExt3Slice (c : Cursor) (n : Nat) :
    Except String (ByteArray × Cursor) :=
  c.readCanonicalFeltsSlice (n * 3)

private def Cursor.finish (c : Cursor) : Except String Unit :=
  if c.pos == c.bytes.size then .ok ()
  else .error s!"ep1: {c.bytes.size - c.pos} trailing byte(s)"

@[inline] private def pushU64LE (buf : ByteArray) (v : Nat) : ByteArray :=
  let u := UInt64.ofNat v
  (((((((buf.push (u &&& 0xFF).toUInt8)
    |>.push ((u >>> 8) &&& 0xFF).toUInt8)
    |>.push ((u >>> 16) &&& 0xFF).toUInt8)
    |>.push ((u >>> 24) &&& 0xFF).toUInt8)
    |>.push ((u >>> 32) &&& 0xFF).toUInt8)
    |>.push ((u >>> 40) &&& 0xFF).toUInt8)
    |>.push ((u >>> 48) &&& 0xFF).toUInt8)
    |>.push ((u >>> 56) &&& 0xFF).toUInt8

@[inline] private def pushCap1 (buf : ByteArray) (digest32 : ByteArray) : ByteArray :=
  (pushU64LE buf 1) ++ digest32

/-! ## `compact-v1` Pinned Decoder → Canonical `CertiFri.P3.Wire.PinnedBatch` Bytes -/

/-- Decode canonical active bitmap bytes, rejecting any non-zero unused high padding bits
and rejecting an all-false activation bitmap. -/
private def decodeActiveBits (c : Cursor) (numCircuits : Nat) :
    Except String (Array Bool × Array Nat × Cursor) := do
  let numBytes := (numCircuits + 7) / 8
  let (raw, c') ← c.take numBytes
  let usedInLast := numCircuits % 8
  if usedInLast != 0 then
    let mask : UInt8 := ~~~((1 <<< usedInLast.toUInt8) - 1)
    if (raw.get! (numBytes - 1) &&& mask) != 0 then
      throw "ep1 compact-v1: noncanonical active bitmap padding"
  let mut active : Array Bool := Array.mkEmpty numCircuits
  let mut activeIndices : Array Nat := #[]
  for i in [0:numCircuits] do
    let b := ((raw.get! (i / 8)) &&& (1 <<< (i % 8).toUInt8)) != 0
    active := active.push b
    if b then activeIndices := activeIndices.push i
  if activeIndices.isEmpty then
    throw "ep1 compact-v1: proof has no active circuits"
  pure (active, activeIndices, c')

/-- Read a `compact-v1` OOD round into its canonical bincode `Vec<Vec<Vec<ExtVal3>>>` bytes. -/
private def readOodRoundToBincode (c : Cursor) (shapes : Array (Nat × Nat)) :
    Except String (ByteArray × Cursor) := do
  let mut out := pushU64LE ByteArray.empty shapes.size
  let mut cur := c
  for (pts, width) in shapes do
    out := pushU64LE out pts
    for _ in [0:pts] do
      out := pushU64LE out width
      let (rowBytes, cur') ← cur.readCanonicalExt3Slice width
      out := out ++ rowBytes
      cur := cur'
  pure (out, cur)

/-- Read a `compact-v1` `PrunedMerklePaths` (`u32 count` + `count * 32B`, with remaining-size
OOM guard) into canonical bincode `Vec<[u8; 32]>` bytes. -/
private def readPrunedHashesToBincode (c : Cursor) : Except String (ByteArray × Cursor) := do
  let (count, c1) ← c.readU32LE
  if count > c1.remaining / 32 then
    throw "ep1 compact-v1: sibling hash count exceeds remaining input size"
  let (hashesBytes, c2) ← c1.take (count * 32)
  let out := (pushU64LE ByteArray.empty count) ++ hashesBytes
  pure (out, c2)

/-- Read one `compact-v1` input batch opening (`numQueries * widths` Goldilocks rows +
pruned Merkle hashes) into canonical bincode `BatchMultiOpening` bytes. -/
private def readInputOpeningToBincode (c : Cursor) (numQueries : Nat) (widths : Array Nat) :
    Except String (ByteArray × Cursor) := do
  let mut out := pushU64LE ByteArray.empty numQueries
  let mut cur := c
  for _ in [0:numQueries] do
    out := pushU64LE out widths.size
    for w in widths do
      out := pushU64LE out w
      let (rowBytes, cur') ← cur.readCanonicalFeltsSlice w
      out := out ++ rowBytes
      cur := cur'
  let (proofBytes, cur') ← readPrunedHashesToBincode cur
  pure (out ++ proofBytes, cur')

/-- Decode a canonical `compact-v1` pinned transparent Protocol `v6` outer proof
(`crates/stark-shrinker/src/compact_codec.rs::encode_v6_pinned`) against the decoded
`CertiFri.P3.Wire.Key` and validated `claimsBytes`, reconstructing exact canonical
`CertiFri.P3.Wire.PinnedBatch` bincode bytes ready for `CertiFri.Stark.Profile.verifyBytesPinned`.

Returns `(pinnedBatchBytes, activeCircuitCount)` on success, failing closed on any
version mismatch, non-canonical active padding, non-canonical Goldilocks word (`≥ p`),
invalid FRI log-arity schedule, OOM sibling count, truncated pinned trailer, or trailing byte. -/
def decodeCompactV1PinnedToBatchBytes (key : Key) (claimsBytes compactPayload : ByteArray) :
    Except String (ByteArray × Nat) := do
  if !key.params.stage1Pinning then
    throw "ep1 compact-v1: outer verifying key has stage_1_pinning=0 (Stage-1 pinning is mandatory)"
  if key.params.capHeight != 0 then
    throw s!"ep1 compact-v1: unsupported cap_height {key.params.capHeight} (expected 0)"
  if (decodeClaims claimsBytes).isNone then
    throw "ep1 compact-v1: malformed expected claims bytes"
  let cur0 : Cursor := { bytes := compactPayload, pos := 0 }
  let (ver, cur1) ← cur0.readU8
  if ver != COMPACT_CODEC_VERSION then
    throw s!"ep1 compact-v1: unsupported codec version {ver} (expected {COMPACT_CODEC_VERSION})"
  let numCircuits := key.circuits.size
  let (active, activeIndices, cur2) ← decodeActiveBits cur1 numCircuits
  let numActive := activeIndices.size
  let (logDegBytes, cur3) ← cur2.take numActive
  let mut maxLogDeg : Nat := 0
  for i in [0:numActive] do
    let ld := (logDegBytes.get! i).toNat
    if ld > maxLogDeg then maxLogDeg := ld
  let logBlowup := key.params.logBlowup
  let maxLogLde := maxLogDeg + logBlowup
  if maxLogLde > 32 then
    throw s!"ep1 compact-v1: max_log_lde {maxLogLde} exceeds Goldilocks two-adicity 32"

  -- Compute exact fixed-shape OOD and batch widths from trusted `key`.
  -- For transparent `GoldilocksBlake3V6Config`, `omit_unused_next_row_openings` and
  -- `omit_inactive_preprocessed_openings` are both `false`.
  let mut s1Ood : Array (Nat × Nat) := Array.mkEmpty numActive
  let mut s1Widths : Array Nat := Array.mkEmpty numActive
  let mut s2Ood : Array (Nat × Nat) := Array.mkEmpty numActive
  let mut s2Widths : Array Nat := Array.mkEmpty numActive
  let mut qOod : Array (Nat × Nat) := Array.mkEmpty numActive
  let mut qWidths : Array Nat := Array.mkEmpty numActive
  for ci in activeIndices do
    let some c := key.circuits[ci]?
      | throw s!"ep1 compact-v1: active circuit index {ci} out of bounds"
    s1Ood := s1Ood.push (2, c.mainWidth)
    s1Widths := s1Widths.push c.mainWidth
    s2Ood := s2Ood.push (2, c.stage2Width)
    s2Widths := s2Widths.push c.stage2Width
    let qw := c.quotientDegree * EXTENSION_DEGREE_FP3
    qOod := qOod.push (1, qw)
    qWidths := qWidths.push qw

  let hasPrep := key.preprocessedCommit.isSome
  let mut prepOod : Array (Nat × Nat) := #[]
  let mut prepWidths : Array Nat := #[]
  if hasPrep then
    for ci in [0:numCircuits] do
      if (key.preprocessedIndices.getD ci none).isSome then
        let some c := key.circuits[ci]?
          | throw s!"ep1 compact-v1: preprocessed circuit index {ci} out of bounds"
        let pts := if active.getD ci false then 2 else 1
        prepOod := prepOod.push (pts, c.preprocessedWidth)
        prepWidths := prepWidths.push c.preprocessedWidth

  let batchWidths : Array (Array Nat) :=
    if hasPrep then #[s1Widths, s2Widths, qWidths, prepWidths]
    else #[s1Widths, s2Widths, qWidths]

  -- Read accumulators, 3 single-root Merkle caps, and 3 (or 4) OOD rounds.
  let (accBytes, cur4) ← cur3.readCanonicalExt3Slice numActive
  let (s1Cap, cur5) ← cur4.readDigest32
  let (s2Cap, cur6) ← cur5.readDigest32
  let (qCap, cur7) ← cur6.readDigest32
  let (s1OodBin, cur8) ← readOodRoundToBincode cur7 s1Ood
  let (s2OodBin, cur9) ← readOodRoundToBincode cur8 s2Ood
  let (qOodBin, cur10) ← readOodRoundToBincode cur9 qOod
  let (prepOodBin?, cur11) ←
    if hasPrep then do
      let (pBin, cNext) ← readOodRoundToBincode cur10 prepOod
      pure (some pBin, cNext)
    else
      pure (none, cur10)

  -- Read FRI rounds, log-arities, commit phase caps, PoW witnesses, and final_poly.
  let (numRounds, cur12) ← cur11.readU8
  let (logAritiesBytes, cur13) ← cur12.take numRounds
  let mut curLogH := maxLogLde
  let mut commitCapsBin := pushU64LE ByteArray.empty numRounds
  let mut cur := cur13
  for r in [0:numRounds] do
    let la := (logAritiesBytes.get! r).toNat
    if la == 0 || la > key.params.maxLogArity || la > curLogH then
      throw s!"ep1 compact-v1: invalid FRI log_arity {la} at round {r}"
    curLogH := curLogH - la
    let (cap, cur') ← cur.readDigest32
    commitCapsBin := pushCap1 commitCapsBin cap
    cur := cur'
  if curLogH != logBlowup + key.params.logFinalPolyLen then
    throw s!"ep1 compact-v1: FRI total log reduction mismatch (ended at {curLogH}, expected {logBlowup + key.params.logFinalPolyLen})"

  let (commitPowBytes, cur14) ← cur.readCanonicalFeltsSlice numRounds
  let (queryPowBytes, cur15) ← cur14.readCanonicalFeltBytes
  let expectedFinal := 1 <<< key.params.logFinalPolyLen
  let (finalPolyBytes, cur16) ← cur15.readCanonicalExt3Slice expectedFinal

  -- Read input openings (3 or 4 batches).
  let numQueries := key.params.numQueries
  let mut inputOpeningsBin := pushU64LE ByteArray.empty batchWidths.size
  cur := cur16
  for widths in batchWidths do
    let (openBin, cur') ← readInputOpeningToBincode cur numQueries widths
    inputOpeningsBin := inputOpeningsBin ++ openBin
    cur := cur'

  -- Read commit phase openings (`numRounds` steps).
  let mut commitOpeningsBin := pushU64LE ByteArray.empty numRounds
  for r in [0:numRounds] do
    let laByte := logAritiesBytes.get! r
    let expectedSibs := (1 <<< laByte.toNat) - 1
    commitOpeningsBin := commitOpeningsBin.push laByte
    commitOpeningsBin := pushU64LE commitOpeningsBin numQueries
    for _ in [0:numQueries] do
      commitOpeningsBin := pushU64LE commitOpeningsBin expectedSibs
      let (sibBytes, cur') ← cur.readCanonicalExt3Slice expectedSibs
      commitOpeningsBin := commitOpeningsBin ++ sibBytes
      cur := cur'
    let (proofBytes, cur') ← readPrunedHashesToBincode cur
    commitOpeningsBin := commitOpeningsBin ++ proofBytes
    cur := cur'

  -- Read Stage-1 pinned trailer (`ShardPins` for shard 0: one row per active circuit).
  let mut pinnedBin := pushU64LE (pushU64LE ByteArray.empty 1) numActive
  for ci in activeIndices do
    let some c := key.circuits[ci]?
      | throw s!"ep1 compact-v1: active circuit index {ci} out of bounds"
    let fixedW := if (key.preprocessedIndices.getD ci none).isSome then c.preprocessedWidth else 0
    let pinW := fixedW + c.mainWidth
    pinnedBin := pushU64LE pinnedBin pinW
    let (pinBytes, cur') ← cur.readCanonicalExt3Slice pinW
    pinnedBin := pinnedBin ++ pinBytes
    cur := cur'

  cur.finish

  -- Assemble canonical `CertiFri.P3.Wire.PinnedBatch` bincode bytes:
  -- 1. `active` as `vec bool`
  let mut activeVecBin := pushU64LE ByteArray.empty numCircuits
  for b in active do
    activeVecBin := activeVecBin.push (if b then 1 else 0)
  -- 2. `logDegrees` as `vec u8`
  let logDegVecBin := (pushU64LE ByteArray.empty numActive) ++ logDegBytes

  -- Preamble: 1 header, 0 messages
  let mut out := pushU64LE ByteArray.empty 1  -- headers.len = 1
  out := out ++ activeVecBin
  out := pushCap1 out s1Cap
  out := out ++ logDegVecBin
  out := out ++ claimsBytes
  out := pushU64LE out 0                      -- messages.len = 0

  -- Proofs: 1 ShardProof
  out := pushU64LE out 1                      -- proofs.len = 1
  out := out ++ activeVecBin
  out := pushCap1 out s1Cap
  out := pushCap1 out s2Cap
  out := pushCap1 out qCap
  out := pushU64LE out numActive
  out := out ++ accBytes
  out := out ++ logDegVecBin
  -- FriProof
  out := out ++ commitCapsBin
  out := pushU64LE out numRounds
  out := out ++ commitPowBytes
  out := out ++ inputOpeningsBin
  out := out ++ commitOpeningsBin
  out := pushU64LE out expectedFinal
  out := out ++ finalPolyBytes
  out := out ++ queryPowBytes
  -- OOD opened values (exact `ShardProof` field order in `CertiFriP3/Wire.lean:939-942`)
  out := out ++ qOodBin
  match prepOodBin? with
  | none => out := out.push 0
  | some pBin => out := (out.push 1) ++ pBin
  out := out ++ s1OodBin
  out := out ++ s2OodBin

  -- Pinned trailer (`Vec<Vec<Vec<ExtVal3>>>`)
  out := out ++ pinnedBin

  pure (out, numActive)

/-! ## `IXSTARK6\0` Envelope Header Types & Pure-Lean Parsers -/

/-- Commitment and FRI parameters parsed from an `IXSTARK6\0` header. -/
structure HeaderParams where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Check whether `HeaderParams` equals one of the three shipped transparent 8-ary EP1 profiles
(`balanced`: `q=58, qpow=28`; `fast`: `q=62, qpow=24`; `compact`: `q=55, qpow=30`). -/
def HeaderParams.isAdmittedEp1Profile (p : HeaderParams) : Bool :=
  p.logBlowup == 4 && p.capHeight == 0 && p.logFinalPolyLen == 8 && p.maxLogArity == 3 &&
  p.commitPowBits == 0 &&
  ((p.numQueries == 58 && p.queryPowBits == 28) ||
   (p.numQueries == 62 && p.queryPowBits == 24) ||
   (p.numQueries == 55 && p.queryPowBits == 30))

/-- Short profile name for admitted 8-ary EP1 profiles. -/
def HeaderParams.ep1ProfileName (p : HeaderParams) : String :=
  if p.numQueries == 58 && p.queryPowBits == 28 then "balanced"
  else if p.numQueries == 62 && p.queryPowBits == 24 then "fast"
  else if p.numQueries == 55 && p.queryPowBits == 30 then "compact"
  else s!"custom(lb={p.logBlowup},q={p.numQueries},qpow={p.queryPowBits})"

/-- Check whether `HeaderParams` equals one of the two shipped transparent v1 profiles
(`DEFAULT_PARAMS`: `lb=3, q=78, qpow=20`; `COMPACT_PARAMS`: `lb=4, q=66, qpow=20`). -/
def HeaderParams.isAdmittedV1Profile (p : HeaderParams) : Bool :=
  p.capHeight == 0 && p.logFinalPolyLen == 0 && p.maxLogArity == 1 && p.commitPowBits == 0 &&
  ((p.logBlowup == 3 && p.numQueries == 78 && p.queryPowBits == 20) ||
   (p.logBlowup == 4 && p.numQueries == 66 && p.queryPowBits == 20))

/-- Exact equality check between an envelope header's parameters and a decoded `KeyParams`
(also requiring `stage1Pinning == true`). -/
private def checkKeyMatchesHeaderParams (key : Key) (hp : HeaderParams) : Except String Unit := do
  if !key.params.stage1Pinning then
    throw "ep1: outer verifying key has stage_1_pinning=0 (production Protocol v6 requires stage_1_pinning=1)"
  let kp := key.params
  unless kp.logBlowup == hp.logBlowup && kp.capHeight == hp.capHeight &&
      kp.logFinalPolyLen == hp.logFinalPolyLen && kp.maxLogArity == hp.maxLogArity &&
      kp.numQueries == hp.numQueries && kp.commitPowBits == hp.commitPowBits &&
      kp.queryPowBits == hp.queryPowBits do
    throw s!"ep1: outer VK parameters do not match IXSTARK6 envelope header \
      (vk lb={kp.logBlowup},cap={kp.capHeight},lfp={kp.logFinalPolyLen},mla={kp.maxLogArity},q={kp.numQueries},cpow={kp.commitPowBits},qpow={kp.queryPowBits} vs \
       hdr lb={hp.logBlowup},cap={hp.capHeight},lfp={hp.logFinalPolyLen},mla={hp.maxLogArity},q={hp.numQueries},cpow={hp.commitPowBits},qpow={hp.queryPowBits})"

private def readHeaderParams (c : Cursor) : Except String (HeaderParams × Cursor) := do
  let (logBlowup, c) ← c.readU16LE
  let (capHeight, c) ← c.readU16LE
  let (logFinalPolyLen, c) ← c.readU16LE
  let (maxLogArity, c) ← c.readU16LE
  let (numQueries, c) ← c.readU16LE
  let (commitPowBits, c) ← c.readU16LE
  let (queryPowBits, c) ← c.readU16LE
  pure ({ logBlowup, capHeight, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }, c)

/-- Parsed header of a transparent Plonkish `IXSTARK6\0` v2 (`B3_All`) or v3 (`Blake3Air`) envelope. -/
structure PlonkishHeader where
  blake3Air : Bool
  compactEncoding : Bool
  hops : Nat
  params : HeaderParams
  shrinkerVkDigest : ByteArray
  innerVkDigest : ByteArray
  claimDigest : ByteArray
  proofLen : Nat
  deriving BEq, DecidableEq

/-- Parse and strictly validate a transparent `--stark-128` Plonkish `IXSTARK6\0` v2/v3 envelope
header (141 bytes) and return `(header, proofPayload)`. -/
def parsePlonkishTransparent (envelope : ByteArray) : Except String (PlonkishHeader × ByteArray) := do
  if envelope.size < PLONKISH_HEADER_LEN then
    throw s!"ep1 plonkish: envelope too short ({envelope.size} bytes, minimum {PLONKISH_HEADER_LEN})"
  if envelope.extract 0 ENVELOPE_MAGIC.size != ENVELOPE_MAGIC then
    throw "ep1 plonkish: invalid magic (expected IXSTARK6\\0)"
  let c : Cursor := { bytes := envelope, pos := ENVELOPE_MAGIC.size }
  let (ver, c) ← c.readU16LE
  let blake3Air ← match ver with
    | 2 => pure false
    | 3 => pure true
    | v => throw s!"ep1 plonkish: unsupported envelope version {v} (expected 2 or 3)"
  let (proto, c) ← c.readU16LE
  if proto != PROTOCOL_VERSION_V6 then
    throw s!"ep1 plonkish: unsupported protocol version {proto} (only Protocol v6 is accepted)"
  let (extDeg, c) ← c.readU16LE
  if extDeg != EXTENSION_DEGREE_FP3 then
    throw s!"ep1 plonkish: unsupported extension degree {extDeg} (only Fp^3 is accepted)"
  let (mode, c) ← c.readU8
  if mode != MODE_STARK_128 then
    throw s!"ep1 plonkish: pure-Lean verifier only admits transparent --stark-128 (mode=1, got {mode})"
  let (batching, c) ← c.readU8
  if batching != FRI_BATCHING_TENSOR then
    throw s!"ep1 plonkish: unsupported FRI batching {batching} (only Tensor=1 is accepted)"
  let (codec, c) ← c.readU8
  let compactEncoding ← match codec with
    | 0 => pure false
    | 1 => pure true
    | v => throw s!"ep1 plonkish: unsupported payload codec tag {v}"
  let (hops, c) ← c.readU8
  if hops < 1 || hops > 4 then
    throw s!"ep1 plonkish: unsupported hop count {hops} (expected 1..4)"
  let (params, c) ← readHeaderParams c
  let (zkRw, c) ← c.readU16LE
  let (minLogDeg, c) ← c.readU16LE
  if zkRw != 0 || minLogDeg != 0 then
    throw s!"ep1 plonkish: transparent --stark-128 envelope must have W_R=0 and min_log_degree=0 (got {zkRw}, {minLogDeg})"
  let (shrinkerVkDigest, c) ← c.readDigest32
  let (innerVkDigest, c) ← c.readDigest32
  let (claimDigest, c) ← c.readDigest32
  let (proofLenU64, c) ← c.readU64LE
  let proofLen := proofLenU64.toNat
  if proofLen == 0 then
    throw "ep1 plonkish: empty proof payload"
  if c.pos != PLONKISH_HEADER_LEN || PLONKISH_HEADER_LEN + proofLen != envelope.size then
    throw s!"ep1 plonkish: envelope length mismatch (header declares {PLONKISH_HEADER_LEN + proofLen}, got {envelope.size})"
  let hdr : PlonkishHeader := {
    blake3Air, compactEncoding, hops, params, shrinkerVkDigest, innerVkDigest, claimDigest, proofLen
  }
  pure (hdr, envelope.extract PLONKISH_HEADER_LEN envelope.size)

/-- Parsed header of a transparent Aiur `IXSTARK6\0` v3 envelope (143 bytes). -/
structure AiurV3Header where
  hops : Nat
  lowering : Nat
  keyPolicy : Nat
  params : HeaderParams
  shrinkerVkDigest : ByteArray
  innerVkDigest : ByteArray
  claimDigest : ByteArray
  proofLen : Nat
  deriving BEq, DecidableEq

/-- Parse and strictly validate a transparent `--stark-128` Aiur `IXSTARK6\0` v3 envelope
header (143 bytes) and return `(header, proofPayload)`. -/
def parseAiurV3Transparent (envelope : ByteArray) : Except String (AiurV3Header × ByteArray) := do
  if envelope.size < AIUR_V3_HEADER_LEN then
    throw s!"ep1 aiur-v3: envelope too short ({envelope.size} bytes, minimum {AIUR_V3_HEADER_LEN})"
  if envelope.extract 0 ENVELOPE_MAGIC.size != ENVELOPE_MAGIC then
    throw "ep1 aiur-v3: invalid magic (expected IXSTARK6\\0)"
  let c : Cursor := { bytes := envelope, pos := ENVELOPE_MAGIC.size }
  let (ver, c) ← c.readU16LE
  if ver != 3 then
    throw s!"ep1 aiur-v3: unsupported envelope version {ver} (expected 3)"
  let (proto, c) ← c.readU16LE
  if proto != PROTOCOL_VERSION_V6 then
    throw s!"ep1 aiur-v3: unsupported protocol version {proto} (only Protocol v6 is accepted)"
  let (extDeg, c) ← c.readU16LE
  if extDeg != EXTENSION_DEGREE_FP3 then
    throw s!"ep1 aiur-v3: unsupported extension degree {extDeg} (only Fp^3 is accepted)"
  let (mode, c) ← c.readU8
  if mode != MODE_STARK_128 then
    throw s!"ep1 aiur-v3: pure-Lean verifier only admits transparent --stark-128 (mode=1, got {mode})"
  let (batching, c) ← c.readU8
  if batching != FRI_BATCHING_TENSOR then
    throw s!"ep1 aiur-v3: unsupported FRI batching {batching} (only Tensor=1 is accepted)"
  let (codec, c) ← c.readU8
  if codec != 1 then
    throw s!"ep1 aiur-v3: unsupported payload codec tag {codec} (only compact-v1=1 is admitted)"
  let (hops, c) ← c.readU8
  if hops < 1 || hops > 2 then
    throw s!"ep1 aiur-v3: unsupported hop count {hops} (expected 1..2)"
  let (lowering, c) ← c.readU8
  if lowering != 1 && lowering != 2 then
    throw s!"ep1 aiur-v3: unsupported Aiur lowering tag {lowering} (expected 1 or 2)"
  let (params, c) ← readHeaderParams c
  let (zkRw, c) ← c.readU16LE
  let (minLogDeg, c) ← c.readU16LE
  if zkRw != 0 || minLogDeg != 0 then
    throw s!"ep1 aiur-v3: transparent --stark-128 envelope must have W_R=0 and min_log_degree=0 (got {zkRw}, {minLogDeg})"
  let (shrinkerVkDigest, c) ← c.readDigest32
  let (innerVkDigest, c) ← c.readDigest32
  let (claimDigest, c) ← c.readDigest32
  let (keyPolicy, c) ← c.readU8
  if keyPolicy > 1 then
    throw s!"ep1 aiur-v3: unsupported key_policy tag {keyPolicy} (expected 0 or 1)"
  let (proofLenU64, c) ← c.readU64LE
  let proofLen := proofLenU64.toNat
  if proofLen == 0 then
    throw "ep1 aiur-v3: empty proof payload"
  if c.pos != AIUR_V3_HEADER_LEN || AIUR_V3_HEADER_LEN + proofLen != envelope.size then
    throw s!"ep1 aiur-v3: envelope length mismatch (header declares {AIUR_V3_HEADER_LEN + proofLen}, got {envelope.size})"
  let hdr : AiurV3Header := {
    hops, lowering, keyPolicy, params, shrinkerVkDigest, innerVkDigest, claimDigest, proofLen
  }
  pure (hdr, envelope.extract AIUR_V3_HEADER_LEN envelope.size)

/-- Parsed header of a transparent standalone Aiur `IXSTARK6\0` v1 envelope (139 bytes). -/
structure AiurV1Header where
  params : HeaderParams
  shrinkerVkDigest : ByteArray
  innerVkDigest : ByteArray
  claimDigest : ByteArray
  proofLen : Nat
  deriving BEq, DecidableEq

/-- Parse and strictly validate a transparent `--stark-128` standalone Aiur `IXSTARK6\0` v1
envelope header (139 bytes) and return `(header, proofPayload)`. -/
def parseAiurV1Transparent (envelope : ByteArray) : Except String (AiurV1Header × ByteArray) := do
  if envelope.size < V1_HEADER_LEN then
    throw s!"ep1 aiur-v1: envelope too short ({envelope.size} bytes, minimum {V1_HEADER_LEN})"
  if envelope.extract 0 ENVELOPE_MAGIC.size != ENVELOPE_MAGIC then
    throw "ep1 aiur-v1: invalid magic (expected IXSTARK6\\0)"
  let c : Cursor := { bytes := envelope, pos := ENVELOPE_MAGIC.size }
  let (ver, c) ← c.readU16LE
  if ver != 1 then
    throw s!"ep1 aiur-v1: unsupported envelope version {ver} (expected 1)"
  let (proto, c) ← c.readU16LE
  if proto != PROTOCOL_VERSION_V6 then
    throw s!"ep1 aiur-v1: unsupported protocol version {proto} (only Protocol v6 is accepted)"
  let (extDeg, c) ← c.readU16LE
  if extDeg != EXTENSION_DEGREE_FP3 then
    throw s!"ep1 aiur-v1: unsupported extension degree {extDeg} (only Fp^3 is accepted)"
  let (mode, c) ← c.readU8
  if mode != MODE_STARK_128 then
    throw s!"ep1 aiur-v1: pure-Lean verifier only admits transparent --stark-128 (mode=1, got {mode})"
  let (batching, c) ← c.readU8
  if batching != FRI_BATCHING_TENSOR then
    throw s!"ep1 aiur-v1: unsupported FRI batching {batching} (only Tensor=1 is accepted)"
  let (params, c) ← readHeaderParams c
  let (zkRw, c) ← c.readU16LE
  let (minLogDeg, c) ← c.readU16LE
  if zkRw != 0 || minLogDeg != 0 then
    throw s!"ep1 aiur-v1: transparent --stark-128 envelope must have W_R=0 and min_log_degree=0 (got {zkRw}, {minLogDeg})"
  let (shrinkerVkDigest, c) ← c.readDigest32
  let (innerVkDigest, c) ← c.readDigest32
  let (claimDigest, c) ← c.readDigest32
  let (proofLenU64, c) ← c.readU64LE
  let proofLen := proofLenU64.toNat
  if proofLen == 0 then
    throw "ep1 aiur-v1: empty proof payload"
  if c.pos != V1_HEADER_LEN || V1_HEADER_LEN + proofLen != envelope.size then
    throw s!"ep1 aiur-v1: envelope length mismatch (header declares {V1_HEADER_LEN + proofLen}, got {envelope.size})"
  let hdr : AiurV1Header := { params, shrinkerVkDigest, innerVkDigest, claimDigest, proofLen }
  pure (hdr, envelope.extract V1_HEADER_LEN envelope.size)

/-! ## End-to-End Pure-Lean EP1 Verifiers (`CertiFri.Stark.Profile.verifyBytesPinned`) -/

/-- **Pure-Lean transparent Plonkish EP1 (`IXSTARK6\0` v2/v3) verifier.**
Validates the envelope header against trusted expected metadata, decodes the outer key
(requiring `stage_1_pinning = 1` and exact parameter parity), reconstructs canonical
`CertiFri.P3.Wire.PinnedBatch` bytes from `compact-v1` (or validates raw bincode when
`compactEncoding = false`), and verifies directly with
`PinnedVerifier.verifyBytesPinnedProduction` (`CertiFri.Stark.Profile.verifyBytesPinned`). -/
def verifyPlonkishEnvelope
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray)
    (expectedBlake3Air expectedCompactEncoding : Bool)
    (expectedHops : Nat) : Except String (PlonkishHeader × Nat) := do
  let (hdr, payload) ← parsePlonkishTransparent envelope
  if !hdr.params.isAdmittedEp1Profile then
    throw s!"ep1 plonkish: outer FRI parameters ({hdr.params.ep1ProfileName}) are not an admitted transparent EP1 profile"
  if hdr.blake3Air != expectedBlake3Air || hdr.compactEncoding != expectedCompactEncoding ||
      hdr.hops != expectedHops then
    throw "ep1 plonkish: envelope encoding/backend/hops mismatch with derived verifier"
  if hdr.shrinkerVkDigest != expectedShrinkerVkDigest then
    throw "ep1 plonkish: shrinker VK digest mismatch"
  if hdr.innerVkDigest != expectedInnerVkDigest then
    throw "ep1 plonkish: inner VK digest mismatch"
  if hdr.claimDigest != expectedClaimDigest then
    throw "ep1 plonkish: claim digest mismatch"
  let some key := decodeKey outerVkBytes
    | throw "ep1 plonkish: invalid outer Protocol v6 verifying key"
  checkKeyMatchesHeaderParams key hdr.params
  let (pinnedBatchBytes, activeCount) ←
    if hdr.compactEncoding then
      decodeCompactV1PinnedToBatchBytes key expectedClaimsBytes payload
    else
      match decodeBatchPinned payload with
      | none => throw "ep1 plonkish: invalid raw pinned BatchProof payload"
      | some pb =>
        if pb.batch.proofs.size != 1 || pb.batch.preamble.headers.size != 1 ||
            !pb.batch.preamble.messages.isEmpty || pb.pinned.size != 1 then
          throw "ep1 plonkish: raw pinned BatchProof must have 1 shard, 1 pin table, and no messages"
        let some sp := pb.batch.proofs[0]?
          | throw "ep1 plonkish: raw pinned BatchProof has no shard proof"
        let active := (sp.active.filter id).size
        pure (payload, active)
  unless verifyBytesPinnedProduction outerVkBytes expectedClaimsBytes pinnedBatchBytes do
    throw "ep1 plonkish: pure-Lean CertiFri.Stark.Profile.verifyBytesPinned verification failed"
  pure (hdr, activeCount)

/-- **Pure-Lean transparent Aiur v3 EP1 (`IXSTARK6\0` v3, 143-byte header) verifier.**
Validates the envelope header against trusted expected metadata (including `keyPolicy`, `hops`,
`lowering`, and `shrinkerVkDigest`), decodes the outer key (`stage_1_pinning = 1`), decodes
`compact-v1` pinned payload into canonical `CertiFri.P3.Wire.PinnedBatch` bytes, and verifies
directly with `PinnedVerifier.verifyBytesPinnedProduction` (`CertiFri.Stark.Profile.verifyBytesPinned`). -/
def verifyAiurV3Envelope
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray)
    (expectedHops expectedLowering expectedKeyPolicy : Nat) : Except String (AiurV3Header × Nat) := do
  let (hdr, payload) ← parseAiurV3Transparent envelope
  if !hdr.params.isAdmittedEp1Profile then
    throw s!"ep1 aiur-v3: outer FRI parameters ({hdr.params.ep1ProfileName}) are not an admitted transparent EP1 profile"
  if hdr.hops != expectedHops then
    throw s!"ep1 aiur-v3: hop count mismatch (expected {expectedHops}, got {hdr.hops})"
  if hdr.lowering != expectedLowering then
    throw s!"ep1 aiur-v3: Aiur lowering mismatch (expected {expectedLowering}, got {hdr.lowering})"
  if hdr.keyPolicy != expectedKeyPolicy then
    throw s!"ep1 aiur-v3: key policy mismatch (expected {expectedKeyPolicy}, got {hdr.keyPolicy})"
  if hdr.shrinkerVkDigest != expectedShrinkerVkDigest then
    throw "ep1 aiur-v3: shrinker VK digest mismatch"
  if hdr.innerVkDigest != expectedInnerVkDigest then
    throw "ep1 aiur-v3: inner VK digest mismatch"
  if hdr.claimDigest != expectedClaimDigest then
    throw "ep1 aiur-v3: claim digest mismatch"
  let some key := decodeKey outerVkBytes
    | throw "ep1 aiur-v3: invalid outer Protocol v6 verifying key"
  checkKeyMatchesHeaderParams key hdr.params
  let (pinnedBatchBytes, activeCount) ←
    decodeCompactV1PinnedToBatchBytes key expectedClaimsBytes payload
  unless verifyBytesPinnedProduction outerVkBytes expectedClaimsBytes pinnedBatchBytes do
    throw "ep1 aiur-v3: pure-Lean CertiFri.Stark.Profile.verifyBytesPinned verification failed"
  pure (hdr, activeCount)

/-- **Pure-Lean transparent standalone Aiur v1 (`IXSTARK6\0` v1, 139-byte header) verifier.**
Validates the envelope header and outer key (`stage_1_pinning = 1`) and verifies the raw
1-shard pinned `BatchProof` directly with `PinnedVerifier.verifyBytesPinnedProduction`
(`CertiFri.Stark.Profile.verifyBytesPinned`). -/
def verifyAiurV1Envelope
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray) :
    Except String AiurV1Header := do
  let (hdr, payload) ← parseAiurV1Transparent envelope
  if !hdr.params.isAdmittedV1Profile then
    throw s!"ep1 aiur-v1: outer FRI parameters are not an admitted transparent v1 profile"
  if hdr.shrinkerVkDigest != expectedShrinkerVkDigest then
    throw "ep1 aiur-v1: shrinker VK digest mismatch"
  if hdr.innerVkDigest != expectedInnerVkDigest then
    throw "ep1 aiur-v1: inner VK digest mismatch"
  if hdr.claimDigest != expectedClaimDigest then
    throw "ep1 aiur-v1: claim digest mismatch"
  let some key := decodeKey outerVkBytes
    | throw "ep1 aiur-v1: invalid outer Protocol v6 verifying key"
  checkKeyMatchesHeaderParams key hdr.params
  match decodeBatchPinned payload with
  | none => throw "ep1 aiur-v1: invalid pinned BatchProof payload"
  | some pb =>
    if pb.batch.proofs.size != 1 || pb.batch.preamble.headers.size != 1 ||
        !pb.batch.preamble.messages.isEmpty || pb.pinned.size != 1 then
      throw "ep1 aiur-v1: pinned BatchProof must have 1 shard, 1 pin table, and no messages"
  unless verifyBytesPinnedProduction outerVkBytes expectedClaimsBytes payload do
    throw "ep1 aiur-v1: pure-Lean CertiFri.Stark.Profile.verifyBytesPinned verification failed"
  pure hdr

/-- Boolean summary wrapper suitable for CLI bridge installation. -/
def verifyCompactV1PinnedDirect (outerVkBytes expectedClaimsBytes compactPayload : ByteArray) : Bool :=
  match decodeKey outerVkBytes with
  | none => false
  | some key =>
    match decodeCompactV1PinnedToBatchBytes key expectedClaimsBytes compactPayload with
    | .error _ => false
    | .ok (pinnedBatchBytes, _) =>
      verifyBytesPinnedProduction outerVkBytes expectedClaimsBytes pinnedBatchBytes

end Ix.Cert.MultiStark.Ep1PureVerifier
