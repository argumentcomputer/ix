import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-!
# Certified `v7-128-zk` Prover & Verifier (`IxMP.Prover.V7Zk`)

Self-contained pure-Lean `v7-128-zk` FRI prover, verifier, and canonical
`F9 02 [0x00, 0x06]` binary wire codec over `IxMP.Field.Goldilocks` and
`IxMP.Field.Fp5`.

- Parameterized by `Hash64` (`hashBytes`, `hashPair128`), failing closed if any
  digest or salt is not exactly 64 bytes. Zero BLAKE3 imports.
- Uses Goldilocks primitive root `g = 7` via `Goldilocks.pow` for radix-2 NTT
  and coset LDE with zero edits to existing field or NTT modules.
- Uses explicit pure `trace` and `salts` inputs (zero hidden randomness).
- Enforces `F9 02 [0x00, 0x06]` framing, `fixedOuterShape = true`, certified
  128-bit parameters (`(logBlowup = 3, numQueries >= 187)` or
  `(logBlowup = 4, numQueries >= 142)`, up to `maxBatchShards = 4096`), canonical
  field elements, exact array shapes, 64-byte digests/salts, and zero trailing bytes.
-/

set_option autoImplicit false

namespace IxMP.Prover.V7Zk

open IxMP.Field

/-! ## Constants & Hash Interface -/

/-- Digest and salt size in bytes for single-block 128-byte Merkle hashing. -/
def digestSize : Nat := 64

/-- Canonical `F9 02 [0x00, 0x06]` wire header. -/
def f902Header : ByteArray := ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]

/-- Domain tag for `v7-128-zk` Fiat-Shamir transcripts. -/
def tagTransDomain : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x2D, 0x56, 0x37, 0x2D, 0x31, 0x32, 0x38, 0x2D, 0x5A, 0x4B]

def tagTransInit : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x54, 0x37, 0x49, 0x4E, 0x49, 0x54]

def tagTransAbsorb : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x54, 0x37, 0x41, 0x42, 0x53, 0x42]

def tagTransSqueeze : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x54, 0x37, 0x53, 0x51, 0x5A, 0x30]

def tagTransRatchet : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x54, 0x37, 0x52, 0x54, 0x43, 0x48]

def tagLeaf0 : ByteArray := ByteArray.mk #[0x49, 0x58, 0x4C, 0x30]
def tagLeafF : ByteArray := ByteArray.mk #[0x49, 0x58, 0x4C, 0x46]
def tagSaltF : ByteArray := ByteArray.mk #[0x49, 0x58, 0x53, 0x46]

def labelParams : ByteArray := ByteArray.mk #[0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]
def labelPub : ByteArray := ByteArray.mk #[0x70, 0x75, 0x62]
def labelTrace : ByteArray := ByteArray.mk #[0x74, 0x72, 0x61, 0x63, 0x65]
def labelAlpha : ByteArray := ByteArray.mk #[0x61, 0x6C, 0x70, 0x68, 0x61]
def labelFri : ByteArray := ByteArray.mk #[0x66, 0x72, 0x69]
def labelFinal : ByteArray := ByteArray.mk #[0x66, 0x69, 0x6E, 0x61, 0x6C]
def labelQuery : ByteArray := ByteArray.mk #[0x71, 0x75, 0x65, 0x72, 0x79]

/-- 64-byte hash interface (e.g. BLAKE2b-512), decoupled from concrete crypto. -/
structure Hash64 where
  hashBytes : ByteArray → ByteArray
  hashPair128 : ByteArray → ByteArray → ByteArray

/-- Hash arbitrary bytes, failing closed unless output is exactly 64 bytes. -/
@[inline] def hashBytesChecked (H : Hash64) (msg : ByteArray) : Option ByteArray :=
  let d := H.hashBytes msg
  if d.size == digestSize then some d else none

/-- Hash two 64-byte digests (single 128-byte block), failing closed on bad sizes. -/
@[inline] def hashPairChecked (H : Hash64) (left right : ByteArray) : Option ByteArray :=
  if left.size == digestSize && right.size == digestSize then
    let d := H.hashPair128 left right
    if d.size == digestSize then some d else none
  else
    none

/-! ## Little-Endian Byte Encoding & Decoding Primitives -/

@[inline] def encU8 (b : UInt8) : ByteArray := ByteArray.mk #[b]

@[inline] def encBool (flag : Bool) : ByteArray :=
  encU8 (if flag then 1 else 0)

def encU32LE (n : Nat) : ByteArray :=
  let b0 := (n % 256).toUInt8
  let b1 := ((n / 256) % 256).toUInt8
  let b2 := ((n / 65536) % 256).toUInt8
  let b3 := ((n / 16777216) % 256).toUInt8
  ByteArray.mk #[b0, b1, b2, b3]

def encU64LE (x : UInt64) : ByteArray :=
  ByteArray.mk #[
    x.toUInt8,
    (x >>> 8).toUInt8,
    (x >>> 16).toUInt8,
    (x >>> 24).toUInt8,
    (x >>> 32).toUInt8,
    (x >>> 40).toUInt8,
    (x >>> 48).toUInt8,
    (x >>> 56).toUInt8
  ]

@[inline] def encGoldilocks (x : Goldilocks) : ByteArray :=
  encU64LE x.val

def encFp5 (x : Fp5) : ByteArray :=
  encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
  encGoldilocks x.c3 ++ encGoldilocks x.c4

def readU8? (buf : ByteArray) (off : Nat) : Option (UInt8 × Nat) :=
  match buf.data[off]? with
  | some b => some (b, off + 1)
  | none => none

def readBool? (buf : ByteArray) (off : Nat) : Option (Bool × Nat) := do
  let (b, off') ← readU8? buf off
  if b == 0 then some (false, off')
  else if b == 1 then some (true, off')
  else none

def readU32LE? (buf : ByteArray) (off : Nat) : Option (Nat × Nat) := do
  let (b0, o1) ← readU8? buf off
  let (b1, o2) ← readU8? buf o1
  let (b2, o3) ← readU8? buf o2
  let (b3, o4) ← readU8? buf o3
  some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, o4)

def readU64LE? (buf : ByteArray) (off : Nat) : Option (UInt64 × Nat) := do
  let (b0, o1) ← readU8? buf off
  let (b1, o2) ← readU8? buf o1
  let (b2, o3) ← readU8? buf o2
  let (b3, o4) ← readU8? buf o3
  let (b4, o5) ← readU8? buf o4
  let (b5, o6) ← readU8? buf o5
  let (b6, o7) ← readU8? buf o6
  let (b7, o8) ← readU8? buf o7
  let v : UInt64 :=
    b0.toUInt64 |||
    (b1.toUInt64 <<< 8) |||
    (b2.toUInt64 <<< 16) |||
    (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) |||
    (b5.toUInt64 <<< 40) |||
    (b6.toUInt64 <<< 48) |||
    (b7.toUInt64 <<< 56)
  some (v, o8)

def readGoldilocks? (buf : ByteArray) (off : Nat) : Option (Goldilocks × Nat) := do
  let (v, off') ← readU64LE? buf off
  if v < Goldilocks.MOD_U64 then some (⟨v⟩, off') else none

def readFp5? (buf : ByteArray) (off : Nat) : Option (Fp5 × Nat) := do
  let (c0, o1) ← readGoldilocks? buf off
  let (c1, o2) ← readGoldilocks? buf o1
  let (c2, o3) ← readGoldilocks? buf o2
  let (c3, o4) ← readGoldilocks? buf o3
  let (c4, o5) ← readGoldilocks? buf o4
  some (⟨c0, c1, c2, c3, c4⟩, o5)

def readFixedBytes? (buf : ByteArray) (off len : Nat) : Option (ByteArray × Nat) :=
  if off + len ≤ buf.size then
    some (buf.extract off (off + len), off + len)
  else
    none

@[inline] def readDigest64? (buf : ByteArray) (off : Nat) : Option (ByteArray × Nat) :=
  readFixedBytes? buf off digestSize

def readExactLoop {α : Type} (readElem : ByteArray → Nat → Option (α × Nat))
    (buf : ByteArray) : Nat → Nat → Array α → Option (Array α × Nat)
  | 0, off, acc => some (acc, off)
  | n + 1, off, acc => do
    let (x, off') ← readElem buf off
    readExactLoop readElem buf n off' (acc.push x)

def encArrayInto {α : Type} (encElem : ByteArray → α → ByteArray)
    (arr : Array α) : Nat → ByteArray → ByteArray
  | 0, buf => buf
  | rem + 1, buf =>
    let idx := arr.size - (rem + 1)
    match arr[idx]? with
    | some x => encArrayInto encElem arr rem (encElem buf x)
    | none => buf

def encArrayExact {α : Type} (encElem : ByteArray → α → ByteArray)
    (buf : ByteArray) (arr : Array α) : ByteArray :=
  encArrayInto encElem arr arr.size buf

def encArrayU32 {α : Type} (encElem : ByteArray → α → ByteArray)
    (buf : ByteArray) (arr : Array α) : ByteArray :=
  encArrayExact encElem (buf ++ encU32LE arr.size) arr

def readArrayExact {α : Type} (readElem : ByteArray → Nat → Option (α × Nat))
    (buf : ByteArray) (off count : Nat) : Option (Array α × Nat) :=
  readExactLoop readElem buf count off #[]

def readArrayU32Exact {α : Type} (readElem : ByteArray → Nat → Option (α × Nat))
    (buf : ByteArray) (off expected : Nat) : Option (Array α × Nat) := do
  let (count, o1) ← readU32LE? buf off
  if count == expected then
    readArrayExact readElem buf o1 expected
  else
    none

/-! ## Parameters & FRI Schedule -/

/-- Parameters for `v7-128-zk` FRI proofs. -/
structure V7ZkParams where
  logBlowup : Nat
  numQueries : Nat
  fixedOuterShape : Bool := true
  logDegree : Nat
  logFoldArity : Nat
  deriving DecidableEq, BEq

namespace V7ZkParams

/-- Maximum batch shard count supported under harmonized `CDHZ25` `v7` floors. -/
def maxBatchShards : Nat := 4096

/-- Validate a batch shard count against `maxBatchShards`. -/
def validBatchShards (shards : Nat) : Bool :=
  0 < shards && shards ≤ maxBatchShards

/-- Certified 128-bit fast preset with `logBlowup = 3`, `numQueries = 187` (`CDHZ25` `≤ 4,096` shards). -/
def preset128Lb3 (logDegree : Nat := 2) (logFoldArity : Nat := 1) : V7ZkParams :=
  { logBlowup := 3
    numQueries := 187
    fixedOuterShape := true
    logDegree := logDegree
    logFoldArity := logFoldArity }

/-- Certified 128-bit compact preset with `logBlowup = 4`, `numQueries = 142` (`CDHZ25` `≤ 4,096` shards). -/
def preset128Lb4 (logDegree : Nat := 2) (logFoldArity : Nat := 1) : V7ZkParams :=
  { logBlowup := 4
    numQueries := 142
    fixedOuterShape := true
    logDegree := logDegree
    logFoldArity := logFoldArity }

/-- Strict validator for certified 128-bit `v7-128-zk` parameters (`CDHZ25` `≤ 4,096` shards). -/
def isCertified128 (p : V7ZkParams) : Bool :=
  p.fixedOuterShape &&
  p.logDegree + p.logBlowup ≤ 32 &&
  1 ≤ p.logFoldArity &&
  p.logFoldArity ≤ 8 &&
  ((p.logBlowup == 3 && 187 ≤ p.numQueries) ||
   (p.logBlowup == 4 && 142 ≤ p.numQueries))

/-- Domain log-size `logDegree + logBlowup`. -/
@[inline] def logDomain (p : V7ZkParams) : Nat := p.logDegree + p.logBlowup

/-- Domain size `2 ^ (logDegree + logBlowup)`. -/
@[inline] def domainSize (p : V7ZkParams) : Nat := 2 ^ p.logDomain

/-- Trace size `2 ^ logDegree`. -/
@[inline] def traceSize (p : V7ZkParams) : Nat := 2 ^ p.logDegree

end V7ZkParams

/-- Folding step sizes reducing remaining degree log `remDeg` down to `0`. -/
def friFoldSteps (remDeg logFoldArity : Nat) : List Nat :=
  match remDeg with
  | 0 => []
  | d + 1 =>
    let arity := Nat.max 1 logFoldArity
    let step := Nat.min arity (d + 1)
    step :: friFoldSteps ((d + 1) - step) arity
termination_by remDeg
decreasing_by
  have h1 : 0 < step := Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_max_left _ _), Nat.succ_pos d⟩
  exact Nat.sub_lt (Nat.succ_pos d) h1

/-- Number of intermediate committed FRI layers (`steps.length - 1`). -/
def numIntermediateLayers (p : V7ZkParams) : Nat :=
  (friFoldSteps p.logDegree p.logFoldArity).length - 1

/-- Number of coset buckets at layer 0. -/
def numBuckets0 (p : V7ZkParams) : Nat :=
  match friFoldSteps p.logDegree p.logFoldArity with
  | [] => 2 ^ p.logBlowup
  | s0 :: _ => 2 ^ (p.logDomain - s0)

def encParams (p : V7ZkParams) : ByteArray :=
  encU32LE p.logBlowup ++
  encU32LE p.numQueries ++
  encBool p.fixedOuterShape ++
  encU32LE p.logDegree ++
  encU32LE p.logFoldArity

def readParams? (buf : ByteArray) (off : Nat) : Option (V7ZkParams × Nat) := do
  let (lb, o1) ← readU32LE? buf off
  let (nq, o2) ← readU32LE? buf o1
  let (fx, o3) ← readBool? buf o2
  let (ld, o4) ← readU32LE? buf o3
  let (fa, o5) ← readU32LE? buf o4
  let p : V7ZkParams :=
    { logBlowup := lb
      numQueries := nq
      fixedOuterShape := fx
      logDegree := ld
      logFoldArity := fa }
  if p.isCertified128 then some (p, o5) else none

/-! ## Proof Structures & Well-Formedness -/

/-- Layer-0 base-field query opening (values, explicit 64B salts, Merkle paths). -/
structure Layer0Opening where
  values : Array Goldilocks
  salts : Array ByteArray
  paths : Array (Array ByteArray)
  deriving DecidableEq, BEq

/-- FRI layer `r >= 1` extension-field query opening. -/
structure FriLayerOpening where
  values : Array Fp5
  salts : Array ByteArray
  paths : Array (Array ByteArray)
  deriving DecidableEq, BEq

/-- Complete opening across layer 0 and all intermediate FRI layers for one query. -/
structure QueryOpening where
  layer0 : Layer0Opening
  friLayers : Array FriLayerOpening
  deriving DecidableEq, BEq

/-- Self-contained `v7-128-zk` proof. -/
structure V7ZkProof where
  params : V7ZkParams
  traceRoot : ByteArray
  friRoots : Array ByteArray
  finalConst : Fp5
  queries : Array QueryOpening
  deriving DecidableEq, BEq

def isCanonicalGoldilocks (x : Goldilocks) : Bool :=
  x.val < Goldilocks.MOD_U64

def isCanonicalFp5 (x : Fp5) : Bool :=
  isCanonicalGoldilocks x.c0 &&
  isCanonicalGoldilocks x.c1 &&
  isCanonicalGoldilocks x.c2 &&
  isCanonicalGoldilocks x.c3 &&
  isCanonicalGoldilocks x.c4

def allDigest64 (arr : Array ByteArray) : Bool :=
  arr.all (fun d => d.size == digestSize)

def allPathsWF (depth : Nat) (paths : Array (Array ByteArray)) : Bool :=
  paths.all (fun path => path.size == depth && allDigest64 path)

def layer0OpeningWF (arity depth : Nat) (op : Layer0Opening) : Bool :=
  op.values.size == arity &&
  op.values.all isCanonicalGoldilocks &&
  op.salts.size == arity &&
  allDigest64 op.salts &&
  op.paths.size == arity &&
  allPathsWF depth op.paths

def friLayerOpeningWF (arity depth : Nat) (op : FriLayerOpening) : Bool :=
  op.values.size == arity &&
  op.values.all isCanonicalFp5 &&
  op.salts.size == arity &&
  allDigest64 op.salts &&
  op.paths.size == arity &&
  allPathsWF depth op.paths

/-- Expected `(step, logN)` shapes for intermediate FRI layers `r >= 1`. -/
def friLayerShapes (logN : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | s :: rest => (s, logN) :: friLayerShapes (logN - s) rest

def checkFriOpeningsWF : List (Nat × Nat) → List FriLayerOpening → Bool
  | [], [] => true
  | (s, logN) :: restShapes, op :: restOps =>
    friLayerOpeningWF (2 ^ s) logN op && checkFriOpeningsWF restShapes restOps
  | _, _ => false

def layer0Step (p : V7ZkParams) : Nat :=
  match friFoldSteps p.logDegree p.logFoldArity with
  | [] => 0
  | s0 :: _ => s0

def friRestSteps (p : V7ZkParams) : List Nat :=
  match friFoldSteps p.logDegree p.logFoldArity with
  | [] => []
  | _ :: rest => rest

def friRestShapes (p : V7ZkParams) : List (Nat × Nat) :=
  friLayerShapes (p.logDomain - layer0Step p) (friRestSteps p)

def queryOpeningWF (p : V7ZkParams) (q : QueryOpening) : Bool :=
  let s0 := layer0Step p
  layer0OpeningWF (2 ^ s0) p.logDomain q.layer0 &&
  checkFriOpeningsWF (friRestShapes p) q.friLayers.toList

/-- Strict structural and canonicality predicate for `V7ZkProof`. -/
def V7ZkProof.wellFormed (proof : V7ZkProof) : Bool :=
  let p := proof.params
  p.isCertified128 &&
  p.numQueries < 4294967296 &&
  proof.traceRoot.size == digestSize &&
  proof.friRoots.size == numIntermediateLayers p &&
  allDigest64 proof.friRoots &&
  isCanonicalFp5 proof.finalConst &&
  proof.queries.size == p.numQueries &&
  proof.queries.all (queryOpeningWF p)

/-! ## Canonical `F9 02 [0x00, 0x06]` Wire Codec -/

def encDigestInto (buf d : ByteArray) : ByteArray :=
  buf ++ d

def encGoldilocksInto (buf : ByteArray) (x : Goldilocks) : ByteArray :=
  buf ++ encGoldilocks x

def encFp5Into (buf : ByteArray) (x : Fp5) : ByteArray :=
  buf ++ encFp5 x

def encPathInto (buf : ByteArray) (path : Array ByteArray) : ByteArray :=
  encArrayExact encDigestInto buf path

def encLayer0OpeningInto (buf : ByteArray) (op : Layer0Opening) : ByteArray :=
  let b1 := encArrayExact encGoldilocksInto buf op.values
  let b2 := encArrayExact encDigestInto b1 op.salts
  encArrayExact encPathInto b2 op.paths

def encFriLayerOpeningInto (buf : ByteArray) (op : FriLayerOpening) : ByteArray :=
  let b1 := encArrayExact encFp5Into buf op.values
  let b2 := encArrayExact encDigestInto b1 op.salts
  encArrayExact encPathInto b2 op.paths

def encQueryOpeningInto (buf : ByteArray) (q : QueryOpening) : ByteArray :=
  let b1 := encLayer0OpeningInto buf q.layer0
  encArrayExact encFriLayerOpeningInto b1 q.friLayers

/-- Encode a `V7ZkProof` in the canonical `F9 02 [0x00, 0x06]` wire format. -/
def encodeF902 (proof : V7ZkProof) : ByteArray :=
  let b0 := f902Header ++ encParams proof.params ++ proof.traceRoot
  let b1 := encArrayU32 encDigestInto b0 proof.friRoots
  let b2 := encFp5Into b1 proof.finalConst
  encArrayU32 encQueryOpeningInto b2 proof.queries

def readPath? (depth : Nat) (buf : ByteArray) (off : Nat) : Option (Array ByteArray × Nat) :=
  readArrayExact readDigest64? buf off depth

def readLayer0Opening? (arity depth : Nat) (buf : ByteArray) (off : Nat) :
    Option (Layer0Opening × Nat) := do
  let (vals, o1) ← readArrayExact readGoldilocks? buf off arity
  let (salts, o2) ← readArrayExact readDigest64? buf o1 arity
  let (paths, o3) ← readArrayExact (readPath? depth) buf o2 arity
  some ({ values := vals, salts := salts, paths := paths }, o3)

def readFriLayerOpening? (arity depth : Nat) (buf : ByteArray) (off : Nat) :
    Option (FriLayerOpening × Nat) := do
  let (vals, o1) ← readArrayExact readFp5? buf off arity
  let (salts, o2) ← readArrayExact readDigest64? buf o1 arity
  let (paths, o3) ← readArrayExact (readPath? depth) buf o2 arity
  some ({ values := vals, salts := salts, paths := paths }, o3)

def readFriLayersLoop (buf : ByteArray) :
    List (Nat × Nat) → Nat → Array FriLayerOpening → Option (Array FriLayerOpening × Nat)
  | [], off, acc => some (acc, off)
  | (s, logN) :: rest, off, acc => do
    let (op, off') ← readFriLayerOpening? (2 ^ s) logN buf off
    readFriLayersLoop buf rest off' (acc.push op)

def readQueryOpening? (p : V7ZkParams) (buf : ByteArray) (off : Nat) :
    Option (QueryOpening × Nat) := do
  let (l0, o1) ← readLayer0Opening? (2 ^ layer0Step p) p.logDomain buf off
  let (fls, o2) ← readFriLayersLoop buf (friRestShapes p) o1 #[]
  some ({ layer0 := l0, friLayers := fls }, o2)

/-- Strict decoder for the canonical `F9 02 [0x00, 0x06]` wire format. -/
def decodeF902? (wire : ByteArray) : Option V7ZkProof := do
  let (hdr, o0) ← readFixedBytes? wire 0 4
  if hdr != f902Header then none
  else do
    let (p, o1) ← readParams? wire o0
    let (tRoot, o2) ← readDigest64? wire o1
    let (fRoots, o3) ← readArrayU32Exact readDigest64? wire o2 (numIntermediateLayers p)
    let (fConst, o4) ← readFp5? wire o3
    let (qs, o5) ← readArrayU32Exact (readQueryOpening? p) wire o4 p.numQueries
    if o5 == wire.size then
      some { params := p, traceRoot := tRoot, friRoots := fRoots, finalConst := fConst, queries := qs }
    else
      none

/-! ## Salt-Appended Leaf Commitment & Single-Block 128B Merkle Tree -/

/-- Append an explicit 64-byte salt to a leaf payload, failing closed if `salt.size != 64`. -/
def leafPreimage (payload salt : ByteArray) : Option ByteArray :=
  if salt.size == digestSize then
    some (payload ++ salt)
  else
    none

/-- Domain-tagged leaf preimage for layer 0 (`Goldilocks` value + explicit 64B salt). -/
@[inline] def leafPreimage0 (val : Goldilocks) (salt : ByteArray) : Option ByteArray :=
  leafPreimage (tagLeaf0 ++ encGoldilocks val) salt

/-- Domain-tagged leaf preimage for FRI layer `r >= 1` (`Fp5` value + explicit 64B salt). -/
@[inline] def leafPreimageFri (layerIdx : Nat) (val : Fp5) (salt : ByteArray) : Option ByteArray :=
  leafPreimage (tagLeafF ++ encU32LE layerIdx ++ encFp5 val) salt

/-- Deterministically derive a 64-byte salt for FRI layer `r >= 1` from an explicit base salt. -/
def deriveLayerSalt (H : Hash64) (layerIdx leafIdx : Nat) (baseSalt : ByteArray) :
    Option ByteArray :=
  if baseSalt.size == digestSize then
    hashBytesChecked H (tagSaltF ++ encU32LE layerIdx ++ encU32LE leafIdx ++ baseSalt)
  else
    none

def hashLeavesLoop (H : Hash64) (leaves : Array ByteArray) :
    Nat → Nat → Array ByteArray → Option (Array ByteArray)
  | 0, _, acc => some acc
  | rem + 1, idx, acc => do
    let leaf ← leaves[idx]?
    let d ← hashBytesChecked H leaf
    hashLeavesLoop H leaves rem (idx + 1) (acc.push d)

/-- Hash all leaves into 64-byte digests. -/
def hashLeaves (H : Hash64) (leaves : Array ByteArray) : Option (Array ByteArray) :=
  hashLeavesLoop H leaves leaves.size 0 #[]

def merklePairLoop (H : Hash64) (nodes : Array ByteArray) (idx : Nat) :
    Nat → Array ByteArray → Option (Array ByteArray)
  | 0, acc => some acc
  | rem + 1, acc => do
    let l ← nodes[idx]?
    let r ← nodes[idx + 1]?
    let h ← hashPairChecked H l r
    merklePairLoop H nodes (idx + 2) rem (acc.push h)

/-- Pair-hash one level of 64-byte Merkle nodes (128-byte single-block inputs). -/
def merklePairLayer (H : Hash64) (nodes : Array ByteArray) : Option (Array ByteArray) :=
  if nodes.size % 2 == 0 then
    merklePairLoop H nodes 0 (nodes.size / 2) #[]
  else
    none

/-- Compute the root of a 64-byte node array of exact size `2 ^ depth`. -/
def merkleRootNodes (H : Hash64) : Nat → Array ByteArray → Option ByteArray
  | 0, nodes =>
    match nodes[0]? with
    | some r =>
      if nodes.size == 1 && r.size == digestSize then some r else none
    | none => none
  | d + 1, nodes =>
    if nodes.size == 2 ^ (d + 1) then do
      let next ← merklePairLayer H nodes
      merkleRootNodes H d next
    else
      none

/-- Compute the Merkle root of `leaves` (must have exact length `2 ^ depth`). -/
def merkleRoot (H : Hash64) (depth : Nat) (leaves : Array ByteArray) : Option ByteArray :=
  if leaves.size == 2 ^ depth then do
    let hashed ← hashLeaves H leaves
    merkleRootNodes H depth hashed
  else
    none

def merkleProveNodes (H : Hash64) :
    Nat → Array ByteArray → Nat → Array ByteArray → Option (Array ByteArray)
  | 0, nodes, idx, acc =>
    if nodes.size == 1 && idx == 0 then some acc else none
  | d + 1, nodes, idx, acc =>
    if nodes.size == 2 ^ (d + 1) && idx < 2 ^ (d + 1) then do
      let sib ← nodes[Nat.xor idx 1]?
      let next ← merklePairLayer H nodes
      merkleProveNodes H d next (idx / 2) (acc.push sib)
    else
      none

/-- Generate a bottom-up Merkle authentication path for leaf `idx` from hashed leaf nodes. -/
def merkleProveFromNodes (H : Hash64) (depth : Nat) (hashed : Array ByteArray) (idx : Nat) :
    Option (Array ByteArray) :=
  merkleProveNodes H depth hashed idx #[]

/-- Generate a bottom-up Merkle authentication path for leaf `idx` of `leaves`. -/
def merkleProve (H : Hash64) (depth : Nat) (leaves : Array ByteArray) (idx : Nat) :
    Option (Array ByteArray) :=
  if leaves.size == 2 ^ depth && idx < 2 ^ depth then do
    let hashed ← hashLeaves H leaves
    merkleProveNodes H depth hashed idx #[]
  else
    none

def merkleVerifyNode (H : Hash64) (root : ByteArray) :
    Nat → Nat → ByteArray → Array ByteArray → Nat → Bool
  | 0, idx, cur, path, pOff =>
    idx == 0 && pOff == path.size && cur.size == digestSize && cur == root
  | d + 1, idx, cur, path, pOff =>
    match path[pOff]? with
    | none => false
    | some sib =>
      let pair := if idx % 2 == 0 then hashPairChecked H cur sib else hashPairChecked H sib cur
      match pair with
      | none => false
      | some next => merkleVerifyNode H root d (idx / 2) next path (pOff + 1)

/-- Verify a bottom-up Merkle authentication path against `root` for `leaf` at `idx`. -/
def merkleVerify (H : Hash64) (root : ByteArray) (depth idx : Nat)
    (leaf : ByteArray) (path : Array ByteArray) : Bool :=
  if root.size == digestSize && path.size == depth && idx < 2 ^ depth then
    match hashBytesChecked H leaf with
    | none => false
    | some h => merkleVerifyNode H root depth idx h path 0
  else
    false

/-! ## Adaptive `v7` Fiat-Shamir Transcript -/

/-- Pure domain-separated Fiat-Shamir transcript over `Hash64`. -/
structure Transcript where
  state : ByteArray
  deriving DecidableEq, BEq

namespace Transcript

/-- Initialize a transcript from a domain tag. -/
def init (H : Hash64) (domainTag : ByteArray) : Option Transcript := do
  let s ← hashBytesChecked H (tagTransInit ++ encU32LE domainTag.size ++ domainTag)
  some ⟨s⟩

/-- Absorb a labeled message into the transcript state. -/
def absorb (H : Hash64) (t : Transcript) (label msg : ByteArray) : Option Transcript :=
  if t.state.size == digestSize then do
    let s ← hashBytesChecked H
      (tagTransAbsorb ++ t.state ++ encU32LE label.size ++ label ++ encU32LE msg.size ++ msg)
    some ⟨s⟩
  else
    none

/-- Squeeze a 64-byte digest and ratchet the transcript state. -/
def squeezeDigest (H : Hash64) (t : Transcript) (label : ByteArray) :
    Option (ByteArray × Transcript) :=
  if t.state.size == digestSize then do
    let d ← hashBytesChecked H (tagTransSqueeze ++ t.state ++ encU32LE label.size ++ label)
    let s ← hashBytesChecked H (tagTransRatchet ++ t.state ++ d)
    some (d, ⟨s⟩)
  else
    none

/-- Squeeze a canonical `Goldilocks` challenge element. -/
def squeezeGoldilocks (H : Hash64) (t : Transcript) (label : ByteArray) :
    Option (Goldilocks × Transcript) := do
  let (d, t') ← squeezeDigest H t label
  let (v, _) ← readU64LE? d 0
  some (Goldilocks.ofUInt64 v, t')

/-- Squeeze a canonical `Fp5` challenge element from 40 bytes of a 64-byte digest. -/
def squeezeFp5 (H : Hash64) (t : Transcript) (label : ByteArray) :
    Option (Fp5 × Transcript) := do
  let (d, t') ← squeezeDigest H t label
  let (v0, o1) ← readU64LE? d 0
  let (v1, o2) ← readU64LE? d o1
  let (v2, o3) ← readU64LE? d o2
  let (v3, o4) ← readU64LE? d o3
  let (v4, _) ← readU64LE? d o4
  let x : Fp5 :=
    ⟨Goldilocks.ofUInt64 v0, Goldilocks.ofUInt64 v1, Goldilocks.ofUInt64 v2,
     Goldilocks.ofUInt64 v3, Goldilocks.ofUInt64 v4⟩
  some (x, t')

end Transcript

/-! ## Goldilocks Radix-2 NTT & Coset LDE (Self-Contained, Generator `g = 7`) -/

/-- Primitive generator `g = 7` of `𝔽_p^*` (`p = 2^64 - 2^32 + 1`). -/
@[inline] def goldilocksGen : Goldilocks := ⟨7⟩

/-- Primitive `2 ^ k`-th root of unity in Goldilocks (`k <= 32`), without `Nat` literals `>= 2^63`. -/
def rootOfUnity (k : Nat) : Goldilocks :=
  Goldilocks.pow goldilocksGen ((0xFFFFFFFF : Nat) <<< (32 - k))

/-- `2⁻¹ mod p`, computed without `Nat` literals `>= 2^63`. -/
def goldilocksInv2 : Goldilocks :=
  Goldilocks.inv ⟨2⟩

def bitReverseLoop : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | bits + 1, x, acc => bitReverseLoop bits (x / 2) (acc * 2 + x % 2)

/-- Bit-reversal of a `logN`-bit index. -/
@[inline] def bitReverse (logN i : Nat) : Nat :=
  bitReverseLoop logN i 0

def bitRevPermLoop (src : Array Goldilocks) (logN : Nat) :
    Nat → Nat → Array Goldilocks → Array Goldilocks
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let rev := bitReverse logN i
    let v := src[rev]?.getD Goldilocks.zero
    bitRevPermLoop src logN rem (i + 1) (acc.push v)

def butterflyInner (arr : Array Goldilocks) (start half : Nat) (wStep : Goldilocks) :
    Nat → Nat → Goldilocks → Array Goldilocks
  | 0, _, _ => arr
  | rem + 1, j, w =>
    let u := arr[start + j]?.getD Goldilocks.zero
    let t := Goldilocks.mul (arr[start + j + half]?.getD Goldilocks.zero) w
    let arr1 := arr.setIfInBounds (start + j) (Goldilocks.add u t)
    let arr2 := arr1.setIfInBounds (start + j + half) (Goldilocks.sub u t)
    butterflyInner arr2 start half wStep rem (j + 1) (Goldilocks.mul w wStep)

def butterflyBlocks (arr : Array Goldilocks) (half m : Nat) (wStep : Goldilocks) :
    Nat → Nat → Array Goldilocks
  | 0, _ => arr
  | rem + 1, start =>
    let arr' := butterflyInner arr start half wStep half 0 Goldilocks.one
    butterflyBlocks arr' half m wStep rem (start + m)

def nttStages (logN : Nat) (omega : Goldilocks) :
    Nat → Nat → Array Goldilocks → Array Goldilocks
  | 0, _, arr => arr
  | rem + 1, s, arr =>
    let half := 2 ^ s
    let m := half * 2
    let n := 2 ^ logN
    let numBlocks := n / m
    let wStep := Goldilocks.pow omega (2 ^ (logN - 1 - s))
    let arr' := butterflyBlocks arr half m wStep numBlocks 0
    nttStages logN omega rem (s + 1) arr'

/-- Forward radix-2 Cooley-Tukey NTT over `2 ^ logN` points using root `omega`. -/
def nttForwardWithRoot (a : Array Goldilocks) (logN : Nat) (omega : Goldilocks) :
    Array Goldilocks :=
  let n := 2 ^ logN
  let perm := bitRevPermLoop a logN n 0 #[]
  nttStages logN omega logN 0 perm

/-- Forward radix-2 NTT over the `2 ^ logN`-th roots of unity in Goldilocks. -/
def nttForward (a : Array Goldilocks) (logN : Nat) : Option (Array Goldilocks) :=
  if logN ≤ 32 && a.size == 2 ^ logN then
    let canon := a.map Goldilocks.canonicalize
    some (nttForwardWithRoot canon logN (rootOfUnity logN))
  else
    none

/-- Inverse radix-2 NTT over the `2 ^ logN`-th roots of unity in Goldilocks. -/
def nttInverse (a : Array Goldilocks) (logN : Nat) : Option (Array Goldilocks) :=
  if logN ≤ 32 && a.size == 2 ^ logN then
    let canon := a.map Goldilocks.canonicalize
    let omegaInv := Goldilocks.inv (rootOfUnity logN)
    let raw := nttForwardWithRoot canon logN omegaInv
    let nInv := Goldilocks.inv (Goldilocks.ofNat (2 ^ logN))
    some (raw.map (fun x => Goldilocks.mul x nInv))
  else
    none

def scaleAndPadLoop (coeffs : Array Goldilocks) (shift : Goldilocks) (nSrc : Nat) :
    Nat → Nat → Goldilocks → Array Goldilocks → Array Goldilocks
  | 0, _, _, acc => acc
  | rem + 1, k, pShift, acc =>
    let v :=
      if k < nSrc then
        Goldilocks.mul (coeffs[k]?.getD Goldilocks.zero) pShift
      else
        Goldilocks.zero
    scaleAndPadLoop coeffs shift nSrc rem (k + 1) (Goldilocks.mul pShift shift) (acc.push v)

/-- Coset Low-Degree Extension: interpolate `trace` on `<ω_{2^logDegree}>` and evaluate on
`g · <ω_{2^(logDegree + logBlowup)}>` where `g = 7`. -/
def cosetLde (trace : Array Goldilocks) (logDegree logBlowup : Nat) :
    Option (Array Goldilocks) :=
  if logDegree + logBlowup ≤ 32 && trace.size == 2 ^ logDegree then do
    let coeffs ← nttInverse trace logDegree
    let nDom := 2 ^ (logDegree + logBlowup)
    let scaled := scaleAndPadLoop coeffs goldilocksGen (2 ^ logDegree) nDom 0 Goldilocks.one #[]
    nttForward scaled (logDegree + logBlowup)
  else
    none

/-! ## FRI Folding Phases -/

def friFoldStepLoop (vals : Array Fp5) (alpha : Fp5) (eta : Goldilocks) (inv2 : Goldilocks) :
    Nat → Nat → Goldilocks → Array Fp5 → Option (Array Fp5)
  | 0, _, _, acc => some acc
  | rem + 1, t, x, acc => do
    let half := vals.size / 2
    let v0 ← vals[t]?
    let v1 ← vals[t + half]?
    let fEven := Fp5.mulBase inv2 (Fp5.add v0 v1)
    let fOdd := Fp5.mulBase (Goldilocks.mul inv2 (Goldilocks.inv x)) (Fp5.sub v0 v1)
    let folded := Fp5.add fEven (Fp5.mul alpha fOdd)
    friFoldStepLoop vals alpha eta inv2 rem (t + 1) (Goldilocks.mul x eta) (acc.push folded)

/-- Fold a `2 ^ step`-element coset bucket evaluated at `x0 * etaBase^t` (`0 <= t < 2^step`)
using challenge `alpha` (`alpha^(2^k)` at binary sub-step `k`). -/
def friFoldCoset (vals : Array Fp5) (x0 etaBase : Goldilocks) (alpha : Fp5) :
    Nat → Option Fp5
  | 0 => do
    let v ← vals[0]?
    if vals.size == 1 then some v.canonicalize else none
  | s + 1 =>
    if vals.size == 2 ^ (s + 1) then do
      let half := 2 ^ s
      let next ← friFoldStepLoop vals alpha etaBase goldilocksInv2 half 0 x0 #[]
      friFoldCoset next (Goldilocks.sqr x0) (Goldilocks.sqr etaBase) (Fp5.sqr alpha) s
    else
      none

def gatherCosetLoop (layer : Array Fp5) (bucket numBuckets : Nat) :
    Nat → Nat → Array Fp5 → Option (Array Fp5)
  | 0, _, acc => some acc
  | rem + 1, t, acc => do
    let v ← layer[bucket + t * numBuckets]?
    gatherCosetLoop layer bucket numBuckets rem (t + 1) (acc.push v)

def gatherCoset0Loop (layer : Array Goldilocks) (bucket numBuckets : Nat) :
    Nat → Nat → Array Goldilocks → Option (Array Goldilocks)
  | 0, _, acc => some acc
  | rem + 1, t, acc => do
    let v ← layer[bucket + t * numBuckets]?
    gatherCoset0Loop layer bucket numBuckets rem (t + 1) (acc.push v)

def friFoldLayerLoop (layer : Array Fp5) (step numBuckets : Nat)
    (shift omega : Goldilocks) (alpha : Fp5) :
    Nat → Nat → Array Fp5 → Option (Array Fp5)
  | 0, _, acc => some acc
  | rem + 1, b, acc => do
    let coset ← gatherCosetLoop layer b numBuckets (2 ^ step) 0 #[]
    let x0 := Goldilocks.mul shift (Goldilocks.pow omega b)
    let etaBase := Goldilocks.pow omega numBuckets
    let folded ← friFoldCoset coset x0 etaBase alpha step
    friFoldLayerLoop layer step numBuckets shift omega alpha rem (b + 1) (acc.push folded)

/-- Fold an entire FRI layer of size `2 ^ logN` by factor `2 ^ step` over its coset domain. -/
def friFoldLayer (layer : Array Fp5) (logN step accum : Nat) (alpha : Fp5) :
    Option (Array Fp5) :=
  if step ≤ logN && layer.size == 2 ^ logN then
    let numBuckets := 2 ^ (logN - step)
    let shift := Goldilocks.pow goldilocksGen (2 ^ accum)
    let omega := rootOfUnity logN
    friFoldLayerLoop layer step numBuckets shift omega alpha numBuckets 0 #[]
  else
    none

/-- Build layer-0 salted preimages for all evaluations on the LDE coset. -/
def buildLeaves0Loop (evals : Array Goldilocks) (salts : Array ByteArray) :
    Nat → Nat → Array ByteArray → Option (Array ByteArray)
  | 0, _, acc => some acc
  | rem + 1, i, acc => do
    let v ← evals[i]?
    let s ← salts[i]?
    let pre ← leafPreimage0 v s
    buildLeaves0Loop evals salts rem (i + 1) (acc.push pre)

/-- Derive per-leaf salted preimages and salts for FRI layer `layerIdx >= 1`. -/
def buildLeavesFriLoop (H : Hash64) (layerIdx : Nat) (evals : Array Fp5)
    (baseSalts : Array ByteArray) :
    Nat → Nat → Array ByteArray → Array ByteArray →
      Option (Array ByteArray × Array ByteArray)
  | 0, _, accSalts, accLeaves => some (accSalts, accLeaves)
  | rem + 1, i, accSalts, accLeaves => do
    let v ← evals[i]?
    let bs ← baseSalts[i]?
    let s ← deriveLayerSalt H layerIdx i bs
    let pre ← leafPreimageFri layerIdx v s
    buildLeavesFriLoop H layerIdx evals baseSalts rem (i + 1) (accSalts.push s) (accLeaves.push pre)

/-- Committed intermediate FRI layer state held by the prover. -/
structure CommittedLayer where
  logN : Nat
  step : Nat
  accum : Nat
  evals : Array Fp5
  salts : Array ByteArray
  hashed : Array ByteArray
  root : ByteArray

/-- Squeeze query indices from the final transcript state. -/
def squeezeQueryIndices (H : Hash64) (t : Transcript) (numBuckets : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, acc => some acc
  | rem + 1, qIdx, acc =>
    if numBuckets == 0 then none
    else do
      let (d, t') ← t.squeezeDigest H (labelQuery ++ encU32LE qIdx)
      let (raw, _) ← readU64LE? d 0
      squeezeQueryIndices H t' numBuckets rem (qIdx + 1) (acc.push (raw.toNat % numBuckets))

/-- Initialize the Fiat-Shamir transcript with params, public input, and trace root. -/
def initChallengeTranscript (H : Hash64) (p : V7ZkParams) (pubInput traceRoot : ByteArray) :
    Option Transcript := do
  let t0 ← Transcript.init H tagTransDomain
  let t1 ← t0.absorb H labelParams (encParams p)
  let t2 ← t1.absorb H labelPub pubInput
  t2.absorb H labelTrace traceRoot

/-- Derive layer challenges `alpha_0 .. alpha_{k-1}` and final transcript state from roots. -/
def deriveChallengesLoop (H : Hash64) (friRoots : Array ByteArray) :
    Nat → Nat → Transcript → Array Fp5 → Option (Array Fp5 × Transcript)
  | 0, _, t, acc => some (acc, t)
  | rem + 1, r, t, acc => do
    let (alpha, t1) ← t.squeezeFp5 H (labelAlpha ++ encU32LE r)
    match rem with
    | 0 => some (acc.push alpha, t1)
    | _ + 1 => do
      let root ← friRoots[r]?
      let t2 ← t1.absorb H (labelFri ++ encU32LE r) root
      deriveChallengesLoop H friRoots rem (r + 1) t2 (acc.push alpha)

/-- Prover FRI folding and commitment loop over `steps`. -/
def proveFriLoop (H : Hash64) (baseSalts : Array ByteArray) :
    List Nat → Nat → Nat → Nat → Array Fp5 → Transcript →
    Array CommittedLayer → Array ByteArray → Array Fp5 →
      Option (Array CommittedLayer × Array ByteArray × Array Fp5 × Transcript × Array Fp5)
  | [], _, _, _, curEvals, t, layers, roots, alphas =>
    some (layers, roots, alphas, t, curEvals)
  | step :: rest, layerIdx, logN, accum, curEvals, t, layers, roots, alphas => do
    let (alpha, t1) ← t.squeezeFp5 H (labelAlpha ++ encU32LE layerIdx)
    let nextEvals ← friFoldLayer curEvals logN step accum alpha
    match rest with
    | [] =>
      some (layers, roots, alphas.push alpha, t1, nextEvals)
    | nextStep :: _ => do
      let nextLogN := logN - step
      let nextAccum := accum + step
      let (lSalts, lLeaves) ← buildLeavesFriLoop H (layerIdx + 1) nextEvals baseSalts
        nextEvals.size 0 #[] #[]
      let hashed ← hashLeaves H lLeaves
      let root ← merkleRootNodes H nextLogN hashed
      let t2 ← t1.absorb H (labelFri ++ encU32LE layerIdx) root
      let cl : CommittedLayer :=
        { logN := nextLogN
          step := nextStep
          accum := nextAccum
          evals := nextEvals
          salts := lSalts
          hashed := hashed
          root := root }
      proveFriLoop H baseSalts rest (layerIdx + 1) nextLogN nextAccum nextEvals t2
        (layers.push cl) (roots.push root) (alphas.push alpha)

def allEqualFp5 (target : Fp5) (arr : Array Fp5) : Bool :=
  arr.all (fun x => x == target)

/-! ## Prover Query Opening Construction -/

def openLayer0Entries (H : Hash64) (logN : Nat) (evals : Array Goldilocks)
    (salts : Array ByteArray) (hashed : Array ByteArray) (bucket numBuckets : Nat) :
    Nat → Nat → Array Goldilocks → Array ByteArray → Array (Array ByteArray) →
      Option Layer0Opening
  | 0, _, vals, ss, ps => some { values := vals, salts := ss, paths := ps }
  | rem + 1, t, vals, ss, ps => do
    let idx := bucket + t * numBuckets
    let v ← evals[idx]?
    let s ← salts[idx]?
    let path ← merkleProveFromNodes H logN hashed idx
    openLayer0Entries H logN evals salts hashed bucket numBuckets rem (t + 1)
      (vals.push v) (ss.push s) (ps.push path)

def openFriEntries (H : Hash64) (cl : CommittedLayer) (bucket numBuckets : Nat) :
    Nat → Nat → Array Fp5 → Array ByteArray → Array (Array ByteArray) →
      Option FriLayerOpening
  | 0, _, vals, ss, ps => some { values := vals, salts := ss, paths := ps }
  | rem + 1, t, vals, ss, ps => do
    let idx := bucket + t * numBuckets
    let v ← cl.evals[idx]?
    let s ← cl.salts[idx]?
    let path ← merkleProveFromNodes H cl.logN cl.hashed idx
    openFriEntries H cl bucket numBuckets rem (t + 1)
      (vals.push v) (ss.push s) (ps.push path)

def openFriLayersLoop (H : Hash64) (layers : Array CommittedLayer) :
    Nat → Nat → Nat → Array FriLayerOpening → Option (Array FriLayerOpening)
  | 0, _, _, acc => some acc
  | rem + 1, lIdx, prevIdx, acc => do
    let cl ← layers[lIdx]?
    let numBuckets := 2 ^ (cl.logN - cl.step)
    let bucket := prevIdx % numBuckets
    let op ← openFriEntries H cl bucket numBuckets (2 ^ cl.step) 0 #[] #[] #[]
    openFriLayersLoop H layers rem (lIdx + 1) bucket (acc.push op)

def buildQueriesLoop (H : Hash64) (p : V7ZkParams) (evals0 : Array Goldilocks)
    (salts0 : Array ByteArray) (hashed0 : Array ByteArray)
    (layers : Array CommittedLayer) (qIdxs : Array Nat) :
    Nat → Nat → Array QueryOpening → Option (Array QueryOpening)
  | 0, _, acc => some acc
  | rem + 1, q, acc => do
    let idx0 ← qIdxs[q]?
    let s0 := layer0Step p
    let nb0 := 2 ^ (p.logDomain - s0)
    let l0 ← openLayer0Entries H p.logDomain evals0 salts0 hashed0 idx0 nb0 (2 ^ s0) 0 #[] #[] #[]
    let fls ← openFriLayersLoop H layers layers.size 0 idx0 #[]
    buildQueriesLoop H p evals0 salts0 hashed0 layers qIdxs rem (q + 1)
      (acc.push { layer0 := l0, friLayers := fls })

/-- Pure, deterministic `v7-128-zk` prover with explicit `trace` and `salts`. -/
def v7ZkProve (H : Hash64) (params : V7ZkParams) (trace : Array Goldilocks)
    (salts : Array ByteArray) (pubInput : ByteArray) : Option V7ZkProof :=
  if params.isCertified128 &&
     params.numQueries < 4294967296 &&
     trace.size == params.traceSize &&
     salts.size == params.domainSize &&
     allDigest64 salts then do
    let evals0 ← cosetLde trace params.logDegree params.logBlowup
    let leaves0 ← buildLeaves0Loop evals0 salts evals0.size 0 #[]
    let hashed0 ← hashLeaves H leaves0
    let traceRoot ← merkleRootNodes H params.logDomain hashed0
    let tInit ← initChallengeTranscript H params pubInput traceRoot
    let steps := friFoldSteps params.logDegree params.logFoldArity
    let evals0Ext := evals0.map Fp5.ofBase
    let (layers, friRoots, _alphas, tAfterFri, finalEvals) ←
      proveFriLoop H salts steps 0 params.logDomain 0 evals0Ext tInit #[] #[] #[]
    let finalConst ← finalEvals[0]?
    if allEqualFp5 finalConst finalEvals then do
      let tFinal ← tAfterFri.absorb H labelFinal (encFp5 finalConst)
      let qIdxs ← squeezeQueryIndices H tFinal (numBuckets0 params) params.numQueries 0 #[]
      let queries ← buildQueriesLoop H params evals0 salts hashed0 layers qIdxs
        qIdxs.size 0 #[]
      some { params := params
             traceRoot := traceRoot
             friRoots := friRoots
             finalConst := finalConst
             queries := queries }
    else
      none
  else
    none

/-! ## Verifier -/

def verifyLayer0Merkle (H : Hash64) (root : ByteArray) (logN bucket numBuckets : Nat)
    (op : Layer0Opening) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, t =>
    match op.values[t]?, op.salts[t]?, op.paths[t]? with
    | some v, some s, some path =>
      match leafPreimage0 v s with
      | some pre =>
        merkleVerify H root logN (bucket + t * numBuckets) pre path &&
        verifyLayer0Merkle H root logN bucket numBuckets op rem (t + 1)
      | none => false
    | _, _, _ => false

def verifyFriMerkle (H : Hash64) (layerIdx : Nat) (root : ByteArray)
    (logN bucket numBuckets : Nat) (op : FriLayerOpening) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, t =>
    match op.values[t]?, op.salts[t]?, op.paths[t]? with
    | some v, some s, some path =>
      match leafPreimageFri layerIdx v s with
      | some pre =>
        merkleVerify H root logN (bucket + t * numBuckets) pre path &&
        verifyFriMerkle H layerIdx root logN bucket numBuckets op rem (t + 1)
      | none => false
    | _, _, _ => false

def verifyFriLayersLoop (H : Hash64) (friRoots : Array ByteArray) (alphas : Array Fp5)
    (finalConst : Fp5) :
    List (Nat × Nat) → Nat → Nat → Nat → Fp5 → Array FriLayerOpening → Nat → Bool
  | [], _, _, _, prevFolded, ops, oIdx =>
    oIdx == ops.size && prevFolded == finalConst
  | (step, logN) :: rest, layerIdx, accum, prevIdx, prevFolded, ops, oIdx =>
    let numBuckets := 2 ^ (logN - step)
    let bucket := prevIdx % numBuckets
    let slot := prevIdx / numBuckets
    match friRoots[oIdx]?, alphas[layerIdx]?, ops[oIdx]? with
    | some root, some alpha, some op =>
      let arity := 2 ^ step
      if op.values.size == arity && op.salts.size == arity && op.paths.size == arity then
        if verifyFriMerkle H layerIdx root logN bucket numBuckets op arity 0 then
          match op.values[slot]? with
          | some linked =>
            if linked == prevFolded then
              let x0 := Goldilocks.mul (Goldilocks.pow goldilocksGen (2 ^ accum))
                (Goldilocks.pow (rootOfUnity logN) bucket)
              let etaBase := Goldilocks.pow (rootOfUnity logN) numBuckets
              match friFoldCoset op.values x0 etaBase alpha step with
              | some folded =>
                verifyFriLayersLoop H friRoots alphas finalConst rest
                  (layerIdx + 1) (accum + step) bucket folded ops (oIdx + 1)
              | none => false
            else false
          | none => false
        else false
      else false
    | _, _, _ => false

def verifyOneQuery (H : Hash64) (p : V7ZkParams) (traceRoot : ByteArray)
    (friRoots : Array ByteArray) (alphas : Array Fp5) (finalConst : Fp5)
    (qIdx : Nat) (q : QueryOpening) : Bool :=
  let steps := friFoldSteps p.logDegree p.logFoldArity
  match steps with
  | [] =>
    let nb := 2 ^ p.logBlowup
    q.layer0.values.size == 1 && q.layer0.salts.size == 1 && q.layer0.paths.size == 1 &&
    q.friLayers.size == 0 &&
    verifyLayer0Merkle H traceRoot p.logDomain qIdx nb q.layer0 1 0 &&
    match q.layer0.values[0]? with
    | some v => Fp5.ofBase v == finalConst
    | none => false
  | s0 :: restSteps =>
    let arity0 := 2 ^ s0
    let nb0 := 2 ^ (p.logDomain - s0)
    if q.layer0.values.size == arity0 && q.layer0.salts.size == arity0 &&
       q.layer0.paths.size == arity0 then
      if verifyLayer0Merkle H traceRoot p.logDomain qIdx nb0 q.layer0 arity0 0 then
        match alphas[0]? with
        | some alpha0 =>
          let x0 := Goldilocks.mul goldilocksGen (Goldilocks.pow (rootOfUnity p.logDomain) qIdx)
          let etaBase := Goldilocks.pow (rootOfUnity p.logDomain) nb0
          let valsExt := q.layer0.values.map Fp5.ofBase
          match friFoldCoset valsExt x0 etaBase alpha0 s0 with
          | some folded0 =>
            verifyFriLayersLoop H friRoots alphas finalConst
              (friLayerShapes (p.logDomain - s0) restSteps)
              1 s0 qIdx folded0 q.friLayers 0
          | none => false
        | none => false
      else false
    else false

def verifyQueriesLoop (H : Hash64) (p : V7ZkParams) (traceRoot : ByteArray)
    (friRoots : Array ByteArray) (alphas : Array Fp5) (finalConst : Fp5)
    (qIdxs : Array Nat) (queries : Array QueryOpening) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, q =>
    match qIdxs[q]?, queries[q]? with
    | some qIdx, some qOp =>
      verifyOneQuery H p traceRoot friRoots alphas finalConst qIdx qOp &&
      verifyQueriesLoop H p traceRoot friRoots alphas finalConst qIdxs queries rem (q + 1)
    | _, _ => false

/-- Verify a decoded `V7ZkProof` (also re-checking `wellFormed` and certification). -/
def v7ZkVerifyProof (H : Hash64) (pubInput : ByteArray) (proof : V7ZkProof) : Bool :=
  if !proof.wellFormed then false
  else
    let p := proof.params
    let steps := friFoldSteps p.logDegree p.logFoldArity
    match initChallengeTranscript H p pubInput proof.traceRoot with
    | none => false
    | some tInit =>
      match deriveChallengesLoop H proof.friRoots steps.length 0 tInit #[] with
      | none => false
      | some (alphas, tAfterFri) =>
        match tAfterFri.absorb H labelFinal (encFp5 proof.finalConst) with
        | none => false
        | some tFinal =>
          match squeezeQueryIndices H tFinal (numBuckets0 p) p.numQueries 0 #[] with
          | none => false
          | some qIdxs =>
            verifyQueriesLoop H p proof.traceRoot proof.friRoots alphas proof.finalConst
              qIdxs proof.queries qIdxs.size 0

/-- Verify a canonical `F9 02 [0x00, 0x06]` wire-encoded `v7-128-zk` proof. -/
def v7ZkVerify (H : Hash64) (pubInput wire : ByteArray) : Bool :=
  match decodeF902? wire with
  | none => false
  | some proof => v7ZkVerifyProof H pubInput proof

end IxMP.Prover.V7Zk
