/-
  512-bit Hash-Addressed Compressed Binary Patricia Trie (`H-CBPT`).

  Implements:
  - 512-bit keys (`Ix.Crypto.Blake2b512.Digest64`) in canonical big-endian bit order
    (`bit 0` = MSB of serialized byte 0, ..., `bit 511` = LSB of serialized byte 63).
  - Compressed radix nodes (`empty`, `leaf`, `branch`) with canonical invariant `WF`:
    every branch has non-empty left & right children and `pref.length + p.length < 512`.
  - Domain-separated `BLAKE2b-512` node hashing reusing:
      * `DomainTag.ixNsNode`        -> `emptyHash`
      * `DomainTag.ixNsChildLeaf`   -> `leafHash`
      * `DomainTag.ixNsChildBranch` -> `branchHash`
    (guaranteed pairwise disjoint by `Blake2b512.all_43_personal_pairwise_disjoint`).
  - Operations: `empty`, `root`, `get`, `insert`, `insertBytes`, `delete`, `toSortedList`.
  - Pure Merkle proof types, provers, verifiers, and canonical wire codecs for:
      * `F8 40` (`ObjectTag.hcbptInclusionProof`)
      * `F8 41` (`ObjectTag.hcbptNonInclusionProof`)
      * `F8 42` (`ObjectTag.hcbptPrefixListingProof`)

  Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `partial`, `@[extern]`, or `Lean.Json`. Standard axioms only.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Hcbpt512

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512

/-! ## Canonical 512-Bit Key Ordering -/

/-- Access 64-bit word `wi` (`0..7`) of `Digest64`. -/
@[inline] def keyWord (k : Digest64) : Nat → UInt64
  | 0 => k.w0 | 1 => k.w1 | 2 => k.w2 | 3 => k.w3
  | 4 => k.w4 | 5 => k.w5 | 6 => k.w6 | 7 => k.w7
  | _ => 0

/-- Serialized little-endian byte `byteIdx` (`0..63`) of `Digest64`. -/
@[inline] def keyByte (k : Digest64) (byteIdx : Nat) : UInt8 :=
  (keyWord k (byteIdx / 8) >>> ((byteIdx % 8) * 8).toUInt64).toUInt8

/-- Canonical big-endian bit `idx` (`0..511`) over the 64 serialized bytes of `k`:
`bit 0` is the MSB of byte 0 (`(w0.toUInt8 >>> 7) &&& 1`), and
`bit 511` is the LSB of byte 63. -/
@[inline] def keyBit (k : Digest64) (idx : Nat) : Bool :=
  let b := keyByte k (idx / 8)
  let shift : UInt8 := (7 - idx % 8).toUInt8
  ((b >>> shift) &&& 1) == 1

/-- Exact 512-bit canonical expansion of `k` (`(keyBits k).length = 512`). -/
def keyBits (k : Digest64) : List Bool :=
  (List.range 512).map (keyBit k)

/-- Compare two 512-bit keys lexicographically in canonical big-endian bit order. -/
def keyLt (a b : Digest64) : Bool :=
  let rec go (i : Nat) : Nat → Bool
    | 0 => false
    | n + 1 =>
      let ba := keyBit a i
      let bb := keyBit b i
      if ba == bb then go (i + 1) n else !ba && bb
  go 0 512

/-- Longest common prefix split: `splitPrefix a b = (common, remA, remB)`. -/
def splitPrefix : List Bool → List Bool → List Bool × List Bool × List Bool
  | x :: xs, y :: ys =>
    if x == y then
      let (c, ra, rb) := splitPrefix xs ys
      (x :: c, ra, rb)
    else
      ([], x :: xs, y :: ys)
  | xs, ys => ([], xs, ys)

/-! ## Binary Framing & Canonical Bit-List Codec -/

/-- Little-endian 32-bit word at `offset`, zero-padded past the end. -/
@[inline] def word32At (bytes : ByteArray) (offset : Nat) : UInt32 :=
  (byteOrZero bytes offset).toUInt32
    ||| ((byteOrZero bytes (offset + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero bytes (offset + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero bytes (offset + 3)).toUInt32 <<< 24)

/-- Pack a bit list MSB-first into `ceil(bits.length / 8)` bytes with zero trailing padding bits. -/
def packBitsAux : List Bool → UInt8 → Nat → ByteArray → ByteArray
  | [], cur, pos, acc =>
    if pos = 0 then acc else acc.push cur
  | b :: rest, cur, pos, acc =>
    let cur' := if b then cur ||| ((1 : UInt8) <<< (7 - pos).toUInt8) else cur
    if pos = 7 then
      packBitsAux rest 0 0 (acc.push cur')
    else
      packBitsAux rest cur' (pos + 1) acc

/-- Pack bits MSB-first into bytes (unused bits in final byte are `0`). -/
def packBits (bits : List Bool) : ByteArray :=
  packBitsAux bits 0 0 (ByteArray.emptyWithCapacity ((bits.length + 7) / 8))

/-- Unpack exactly `bitLen` bits MSB-first starting at `offset`, failing closed if
truncated or if any unused trailing padding bit in the last byte is non-zero. -/
def unpackBitsAt? (bytes : ByteArray) (offset bitLen : Nat) : Option (List Bool × Nat) :=
  let numBytes := (bitLen + 7) / 8
  if offset + numBytes > bytes.size then
    none
  else
    let rem := bitLen % 8
    let paddingOk :=
      if rem = 0 then true
      else
        let lastByte := byteOrZero bytes (offset + numBytes - 1)
        let mask : UInt8 := (((1 : UInt8) <<< (8 - rem).toUInt8) - 1)
        (lastByte &&& mask) == 0
    if !paddingOk then
      none
    else
      let bits := (List.range bitLen).map fun i =>
        let b := byteOrZero bytes (offset + i / 8)
        let shift : UInt8 := (7 - i % 8).toUInt8
        ((b >>> shift) &&& 1) == 1
      some (bits, offset + numBytes)

/-- Canonical bit-string encoding: `bitLen[4 LE] || packedBitsMSB[ceil(bitLen/8)]`. -/
def encodeBits (bits : List Bool) : ByteArray :=
  pushWord32 (ByteArray.emptyWithCapacity 4) bits.length.toUInt32 ++ packBits bits

/-- Fail-closed canonical bit-string decoder rejecting `bitLen > 512`, truncation,
or non-zero trailing padding bits. -/
def decodeBitsAt? (bytes : ByteArray) (offset : Nat) : Option (List Bool × Nat) :=
  if offset + 4 > bytes.size then
    none
  else
    let bitLen := (word32At bytes offset).toNat
    if bitLen > 512 then
      none
    else
      unpackBitsAt? bytes (offset + 4) bitLen

/-! ## Trie Data Type, Well-Formedness & Domain-Separated Hashing -/

/-- Compressed binary Patricia trie node over 512-bit `Digest64` keys. -/
inductive Node where
  | empty
  | leaf (key : Digest64) (val : Digest64)
  | branch (prefixBits : List Bool) (left right : Node)
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev Trie := Node

/-- Empty trie. -/
def empty : Node := .empty

/-- Non-empty well-formedness invariant at path prefix `pref` from the root:
- No `.empty` children anywhere inside a `.branch`.
- Every `.leaf k v` has `pref` as a prefix of `keyBits k`.
- Every `.branch p l r` splits strictly inside `0..511` (`pref.length + p.length < 512`). -/
def WFSub : List Bool → Node → Prop
  | _, .empty => False
  | pref, .leaf k _ => pref.isPrefixOf (keyBits k) = true
  | pref, .branch p l r =>
    pref.length + p.length < 512 ∧
    WFSub (pref ++ p ++ [false]) l ∧
    WFSub (pref ++ p ++ [true]) r

/-- Root-level canonical trie invariant. -/
def WF (n : Node) : Prop :=
  n = .empty ∨ WFSub [] n

/-- Executable boolean checker for `WFSub`. -/
def wfSubBool (pref : List Bool) : Node → Bool
  | .empty => false
  | .leaf k _ => pref.isPrefixOf (keyBits k)
  | .branch p l r =>
    decide (pref.length + p.length < 512) &&
    wfSubBool (pref ++ p ++ [false]) l &&
    wfSubBool (pref ++ p ++ [true]) r

/-- Executable boolean checker for `WF`. -/
def wfBool (n : Node) : Bool :=
  match n with
  | .empty => true
  | _ => wfSubBool [] n

/-- Maximum edge count from root of `n` down to a leaf. -/
def nodeDepth : Node → Nat
  | .empty => 0
  | .leaf _ _ => 0
  | .branch _ l r => 1 + max (nodeDepth l) (nodeDepth r)

/-- Domain-separated empty-trie hash (`DomainTag.ixNsNode`). -/
def emptyHash : Digest64 :=
  hashWithPersonal DomainTag.ixNsNode.personal (ByteArray.mk #[0x00])

/-- Domain-separated leaf hash (`DomainTag.ixNsChildLeaf`). -/
def leafHash (key val : Digest64) : Digest64 :=
  hashWithPersonal DomainTag.ixNsChildLeaf.personal (key.toBytes ++ val.toBytes)

/-- Domain-separated branch hash (`DomainTag.ixNsChildBranch`). -/
def branchHash (prefixBits : List Bool) (leftHash rightHash : Digest64) : Digest64 :=
  hashWithPersonal DomainTag.ixNsChildBranch.personal
    (encodeBits prefixBits ++ leftHash.toBytes ++ rightHash.toBytes)

/-- Recursive content-addressed 512-bit hash of a trie node. -/
def nodeHash : Node → Digest64
  | .empty => emptyHash
  | .leaf k v => leafHash k v
  | .branch p l r => branchHash p (nodeHash l) (nodeHash r)

/-- Root commitment of a trie. -/
def root (n : Node) : Digest64 := nodeHash n

/-! ## Core Trie Operations (`get`, `insert`, `delete`, `toSortedList`) -/

/-- Check whether `bits` matches `keyBits k` starting at bit offset `depth`. -/
def matchPrefixAt (bits : List Bool) (k : Digest64) (depth : Nat) : Bool :=
  match bits with
  | [] => true
  | b :: rest =>
    if depth < 512 && keyBit k depth == b then
      matchPrefixAt rest k (depth + 1)
    else
      false

def getAt (depth : Nat) (n : Node) (k : Digest64) : Option Digest64 :=
  match n with
  | .empty => none
  | .leaf ek ev => if ek == k then some ev else none
  | .branch p l r =>
    let splitIdx := depth + p.length
    if splitIdx < 512 && matchPrefixAt p k depth then
      if keyBit k splitIdx then
        getAt (splitIdx + 1) r k
      else
        getAt (splitIdx + 1) l k
    else
      none

/-- Look up 512-bit key `k` in trie `n`. -/
def get (n : Node) (k : Digest64) : Option Digest64 :=
  getAt 0 n k

/-- Helper to combine two distinct leaves at their exact diverging bit below `pref`. -/
def branchTwoLeaves (prefLen : Nat) (k1 v1 k2 v2 : Digest64) : Node :=
  let (c, r1, r2) := splitPrefix ((keyBits k1).drop prefLen) ((keyBits k2).drop prefLen)
  match r1, r2 with
  | b1 :: _, _ :: _ =>
    if b1 then .branch c (.leaf k2 v2) (.leaf k1 v1)
    else .branch c (.leaf k1 v1) (.leaf k2 v2)
  | _, _ => .leaf k2 v2

def insertSub (prefLen : Nat) (n : Node) (k v : Digest64) : Node :=
  match n with
  | .empty => .leaf k v
  | .leaf ek ev =>
    if ek == k then .leaf k v
    else branchTwoLeaves prefLen ek ev k v
  | .branch p l r =>
    let kRem := (keyBits k).drop prefLen
    match splitPrefix p kRem with
    | (_, [], kb :: _) =>
      if kb then
        .branch p l (insertSub (prefLen + p.length + 1) r k v)
      else
        .branch p (insertSub (prefLen + p.length + 1) l k v) r
    | (c, pb :: pRest, _ :: _) =>
      let oldSub := .branch pRest l r
      if pb then
        .branch c (.leaf k v) oldSub
      else
        .branch c oldSub (.leaf k v)
    | _ => n

/-- Insert or overwrite `(k, v)` in trie `n`, preserving canonical path compression. -/
def insert (n : Node) (k v : Digest64) : Node :=
  insertSub 0 n k v

/-- Convenience helper hashing raw value bytes with `BLAKE2b-512` before inserting. -/
def insertBytes (n : Node) (k : Digest64) (valBytes : ByteArray) : Node :=
  insert n k (Blake2b512.hash valBytes)

/-- Canonical branch re-compression after a child update. -/
def normalizeBranch (p : List Bool) (l r : Node) : Node :=
  match l, r with
  | .empty, .empty => .empty
  | .empty, .leaf rk rv => .leaf rk rv
  | .empty, .branch rp rl rr => .branch (p ++ true :: rp) rl rr
  | .leaf lk lv, .empty => .leaf lk lv
  | .branch lp ll lr, .empty => .branch (p ++ false :: lp) ll lr
  | _, _ => .branch p l r

def deleteAt (depth : Nat) (n : Node) (k : Digest64) : Node :=
  match n with
  | .empty => .empty
  | .leaf ek _ => if ek == k then .empty else n
  | .branch p l r =>
    let splitIdx := depth + p.length
    if splitIdx < 512 && matchPrefixAt p k depth then
      if keyBit k splitIdx then
        normalizeBranch p l (deleteAt (splitIdx + 1) r k)
      else
        normalizeBranch p (deleteAt (splitIdx + 1) l k) r
    else
      n

/-- Delete key `k` from trie `n`, re-compressing branches to preserve canonical `root`. -/
def delete (n : Node) (k : Digest64) : Node :=
  deleteAt 0 n k

/-- Return all `(key, value)` entries in canonical big-endian bit-lexicographic order. -/
def toSortedList : Node → List (Digest64 × Digest64)
  | .empty => []
  | .leaf k v => [(k, v)]
  | .branch _ l r => toSortedList l ++ toSortedList r

/-! ## Merkle Proof Types (`F8 40`, `F8 41`, `F8 42`) -/

/-- One root-to-target branch step inside an `H-CBPT` Merkle proof. -/
structure ProofStep where
  prefixBits : List Bool
  wentRight  : Bool
  sibling    : Digest64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Concatenated bit path traversed by `steps` from root down to the target node. -/
def pathBits : List ProofStep → List Bool
  | [] => []
  | s :: rest => s.prefixBits ++ [s.wentRight] ++ pathBits rest

/-- Recompute the Merkle root from root-to-target `steps` and `targetHash`. -/
def computePath : List ProofStep → Digest64 → Digest64
  | [], targetHash => targetHash
  | s :: rest, targetHash =>
    let childHash := computePath rest targetHash
    if s.wentRight then branchHash s.prefixBits s.sibling childHash
    else branchHash s.prefixBits childHash s.sibling

/-- Side-condition on every proof step: valid branch prefix length (`≤ 511`).
Domain separation between empty, leaf, and branch digests is enforced
cryptographically by distinct RFC 7693 `personal` tags (`ixNsNode`,
`ixNsChildLeaf`, `ixNsChildBranch`). -/
def validSteps (steps : List ProofStep) : Bool :=
  steps.all (fun s => decide (s.prefixBits.length ≤ 511))

/-- `F8 40` inclusion proof for `(key, value)`. -/
structure InclusionProof where
  key   : Digest64
  value : Digest64
  steps : List ProofStep
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Witness explaining why a key is absent from a trie. -/
inductive NonInclusionWitness where
  | emptyTrie
  | divergedBranch (remainingPrefix : List Bool) (leftHash rightHash : Digest64)
  | differentLeaf (existingKey existingVal : Digest64)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `F8 41` non-inclusion proof for absent `key`. -/
structure NonInclusionProof where
  key     : Digest64
  steps   : List ProofStep
  witness : NonInclusionWitness
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Witness proving completeness of all entries matching `queryPrefix`. -/
inductive PrefixListingWitness where
  | emptyTrie
  | divergedBranch (remainingPrefix : List Bool) (leftHash rightHash : Digest64)
  | nonMatchingLeaf (key val : Digest64)
  | matchingSubtree (subtree : Node)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `F8 42` prefix-listing proof returning the complete sorted entries under `queryPrefix`. -/
structure PrefixListingProof where
  queryPrefix : List Bool
  steps       : List ProofStep
  witness     : PrefixListingWitness
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Extract the verified sorted matching entries from a `PrefixListingProof`. -/
def PrefixListingProof.entries (p : PrefixListingProof) : List (Digest64 × Digest64) :=
  match p.witness with
  | .matchingSubtree subtree => toSortedList subtree
  | _ => []

/-! ## Proof Generators & Verifiers -/

def proveInclusionAux (depth : Nat) (n : Node) (k : Digest64) :
    Option (Digest64 × List ProofStep) :=
  match n with
  | .empty => none
  | .leaf ek ev => if ek == k then some (ev, []) else none
  | .branch p l r =>
    let splitIdx := depth + p.length
    if splitIdx < 512 && matchPrefixAt p k depth then
      if keyBit k splitIdx then
        match proveInclusionAux (splitIdx + 1) r k with
        | some (v, rest) => some (v, ⟨p, true, nodeHash l⟩ :: rest)
        | none => none
      else
        match proveInclusionAux (splitIdx + 1) l k with
        | some (v, rest) => some (v, ⟨p, false, nodeHash r⟩ :: rest)
        | none => none
    else
      none

/-- Generate an `F8 40` inclusion proof when `k` is present in `n`. -/
def proveInclusion (n : Node) (k : Digest64) : Option InclusionProof :=
  match proveInclusionAux 0 n k with
  | some (v, steps) => some ⟨k, v, steps⟩
  | none => none

/-- Verify an `F8 40` inclusion proof against `expectedRoot`. -/
def verifyInclusion (expectedRoot : Digest64) (p : InclusionProof) : Bool :=
  validSteps p.steps &&
  (pathBits p.steps).isPrefixOf (keyBits p.key) &&
  (computePath p.steps (leafHash p.key p.value) == expectedRoot)

def proveNonInclusionAux (depth : Nat) (n : Node) (k : Digest64) :
    Option (List ProofStep × NonInclusionWitness) :=
  match n with
  | .empty => some ([], .emptyTrie)
  | .leaf ek ev =>
    if ek == k then none
    else some ([], .differentLeaf ek ev)
  | .branch p l r =>
    let splitIdx := depth + p.length
    if splitIdx < 512 then
      if matchPrefixAt p k depth then
        if keyBit k splitIdx then
          match proveNonInclusionAux (splitIdx + 1) r k with
          | some (rest, w) => some (⟨p, true, nodeHash l⟩ :: rest, w)
          | none => none
        else
          match proveNonInclusionAux (splitIdx + 1) l k with
          | some (rest, w) => some (⟨p, false, nodeHash r⟩ :: rest, w)
          | none => none
      else
        some ([], .divergedBranch p (nodeHash l) (nodeHash r))
    else
      none

/-- Generate an `F8 41` non-inclusion proof when `k` is absent from `n`. -/
def proveNonInclusion (n : Node) (k : Digest64) : Option NonInclusionProof :=
  match proveNonInclusionAux 0 n k with
  | some (steps, w) => some ⟨k, steps, w⟩
  | none => none

/-- Verify an `F8 41` non-inclusion proof against `expectedRoot`. -/
def verifyNonInclusion (expectedRoot : Digest64) (p : NonInclusionProof) : Bool :=
  if !validSteps p.steps then false
  else
    let pref := pathBits p.steps
    match p.witness with
    | .emptyTrie =>
      p.steps.isEmpty && (expectedRoot == emptyHash)
    | .divergedBranch rem lh rh =>
      pref.isPrefixOf (keyBits p.key) &&
      !rem.isEmpty &&
      decide (pref.length + rem.length < 512) &&
      !((pref ++ rem).isPrefixOf (keyBits p.key)) &&
      (computePath p.steps (branchHash rem lh rh) == expectedRoot)
    | .differentLeaf ek ev =>
      pref.isPrefixOf (keyBits p.key) &&
      pref.isPrefixOf (keyBits ek) &&
      (ek != p.key) &&
      (computePath p.steps (leafHash ek ev) == expectedRoot)

def provePrefixListingAux (pref : List Bool) (n : Node) (q : List Bool) :
    List ProofStep × PrefixListingWitness :=
  match n with
  | .empty => ([], .emptyTrie)
  | .leaf k v =>
    if q.isPrefixOf (keyBits k) then ([], .matchingSubtree (.leaf k v))
    else ([], .nonMatchingLeaf k v)
  | .branch p l r =>
    let full := pref ++ p
    if q.isPrefixOf full then
      ([], .matchingSubtree (.branch p l r))
    else if full.isPrefixOf q then
      match q.drop full.length with
      | false :: _ =>
        let (rest, w) := provePrefixListingAux (full ++ [false]) l q
        (⟨p, false, nodeHash r⟩ :: rest, w)
      | true :: _ =>
        let (rest, w) := provePrefixListingAux (full ++ [true]) r q
        (⟨p, true, nodeHash l⟩ :: rest, w)
      | [] =>
        ([], .matchingSubtree (.branch p l r))
    else
      ([], .divergedBranch p (nodeHash l) (nodeHash r))

/-- Generate an `F8 42` prefix-listing proof for bit prefix `queryPrefix`. -/
def provePrefixListing (n : Node) (queryPrefix : List Bool) : PrefixListingProof :=
  let (steps, w) := provePrefixListingAux [] n queryPrefix
  ⟨queryPrefix, steps, w⟩

/-- Verify an `F8 42` prefix-listing proof against `expectedRoot`. -/
def verifyPrefixListing (expectedRoot : Digest64) (p : PrefixListingProof) : Bool :=
  if decide (p.queryPrefix.length > 512) || !validSteps p.steps then false
  else
    let pref := pathBits p.steps
    match p.witness with
    | .emptyTrie =>
      p.steps.isEmpty && (expectedRoot == emptyHash)
    | .divergedBranch rem lh rh =>
      pref.isPrefixOf p.queryPrefix &&
      !rem.isEmpty &&
      decide (pref.length + rem.length < 512) &&
      !((pref ++ rem).isPrefixOf p.queryPrefix) &&
      !(p.queryPrefix.isPrefixOf (pref ++ rem)) &&
      (computePath p.steps (branchHash rem lh rh) == expectedRoot)
    | .nonMatchingLeaf k v =>
      pref.isPrefixOf p.queryPrefix &&
      pref.isPrefixOf (keyBits k) &&
      !(p.queryPrefix.isPrefixOf (keyBits k)) &&
      (computePath p.steps (leafHash k v) == expectedRoot)
    | .matchingSubtree subtree =>
      pref.isPrefixOf p.queryPrefix &&
      (match subtree with
       | .empty => false
       | .leaf k _ => p.queryPrefix.isPrefixOf (keyBits k) && wfSubBool pref subtree
       | .branch bp _ _ => p.queryPrefix.isPrefixOf (pref ++ bp) && wfSubBool pref subtree) &&
      (computePath p.steps (nodeHash subtree) == expectedRoot)

/-! ## Canonical Wire Codecs (`F8 40`, `F8 41`, `F8 42`) -/

def inclusionHeader : ByteArray := Ix.TagRegistry.encodeHeader .hcbptInclusionProof
def nonInclusionHeader : ByteArray := Ix.TagRegistry.encodeHeader .hcbptNonInclusionProof
def prefixListingHeader : ByteArray := Ix.TagRegistry.encodeHeader .hcbptPrefixListingProof

def encodeStep (s : ProofStep) : ByteArray :=
  (encodeBits s.prefixBits).push (if s.wentRight then 1 else 0) ++ s.sibling.toBytes

def decodeStepAt? (bytes : ByteArray) (offset : Nat) : Option (ProofStep × Nat) :=
  match decodeBitsAt? bytes offset with
  | none => none
  | some (pref, off1) =>
    if h : off1 < bytes.size then
      let dirByte := bytes[off1]'h
      let wentRight? : Option Bool :=
        if dirByte = 0 then some false
        else if dirByte = 1 then some true
        else none
      match wentRight?, Digest64.ofBytesAt? bytes (off1 + 1) with
      | some wr, some sib => some (⟨pref, wr, sib⟩, off1 + 65)
      | _, _ => none
    else
      none

def encodeSteps (steps : List ProofStep) : ByteArray :=
  let count := pushWord32 (ByteArray.emptyWithCapacity 4) steps.length.toUInt32
  steps.foldl (fun acc s => acc ++ encodeStep s) count

def decodeStepsBodyAt? (bytes : ByteArray) : Nat → Nat → Option (List ProofStep × Nat)
  | 0, off => some ([], off)
  | n + 1, off =>
    match decodeStepAt? bytes off with
    | none => none
    | some (s, off1) =>
      match decodeStepsBodyAt? bytes n off1 with
      | none => none
      | some (rest, off2) => some (s :: rest, off2)

def decodeStepsAt? (bytes : ByteArray) (offset : Nat) : Option (List ProofStep × Nat) :=
  if offset + 4 > bytes.size then none
  else
    let count := (word32At bytes offset).toNat
    if count > 512 then none
    else decodeStepsBodyAt? bytes count (offset + 4)

def encodeNode : Node → ByteArray
  | .empty => ByteArray.mk #[0x00]
  | .leaf k v => ByteArray.mk #[0x01] ++ k.toBytes ++ v.toBytes
  | .branch p l r => ByteArray.mk #[0x02] ++ encodeBits p ++ encodeNode l ++ encodeNode r

def decodeNodeAt? : Nat → ByteArray → Nat → Option (Node × Nat)
  | 0, _, _ => none
  | fuel + 1, bytes, offset =>
    if h : offset < bytes.size then
      let tag := bytes[offset]'h
      if tag = 0x00 then
        some (.empty, offset + 1)
      else if tag = 0x01 then
        match Digest64.ofBytesAt? bytes (offset + 1), Digest64.ofBytesAt? bytes (offset + 65) with
        | some k, some v => some (.leaf k v, offset + 129)
        | _, _ => none
      else if tag = 0x02 then
        match decodeBitsAt? bytes (offset + 1) with
        | none => none
        | some (p, off1) =>
          match decodeNodeAt? fuel bytes off1 with
          | none => none
          | some (l, off2) =>
            match decodeNodeAt? fuel bytes off2 with
            | none => none
            | some (r, off3) => some (.branch p l r, off3)
      else
        none
    else
      none

def encodeInclusionProof (p : InclusionProof) : ByteArray :=
  inclusionHeader ++ p.key.toBytes ++ p.value.toBytes ++ encodeSteps p.steps

def decodeInclusionProof? (bytes : ByteArray) : Option InclusionProof :=
  match Ix.TagRegistry.peekHeader bytes with
  | .ok h =>
    if h.tag == .hcbptInclusionProof && h.version? == none && h.payloadOffset == 2 then
      match Digest64.ofBytesAt? bytes 2, Digest64.ofBytesAt? bytes 66, decodeStepsAt? bytes 130 with
      | some k, some v, some (steps, offEnd) =>
        if offEnd == bytes.size then some ⟨k, v, steps⟩ else none
      | _, _, _ => none
    else none
  | .error _ => none

def encodeNonInclusionWitness : NonInclusionWitness → ByteArray
  | .emptyTrie => ByteArray.mk #[0x00]
  | .divergedBranch rem lh rh =>
    ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes ++ rh.toBytes
  | .differentLeaf ek ev =>
    ByteArray.mk #[0x02] ++ ek.toBytes ++ ev.toBytes

def decodeNonInclusionWitnessAt? (bytes : ByteArray) (offset : Nat) :
    Option (NonInclusionWitness × Nat) :=
  if h : offset < bytes.size then
    let tag := bytes[offset]'h
    if tag = 0x00 then
      some (.emptyTrie, offset + 1)
    else if tag = 0x01 then
      match decodeBitsAt? bytes (offset + 1) with
      | none => none
      | some (rem, off1) =>
        match Digest64.ofBytesAt? bytes off1, Digest64.ofBytesAt? bytes (off1 + 64) with
        | some lh, some rh => some (.divergedBranch rem lh rh, off1 + 128)
        | _, _ => none
    else if tag = 0x02 then
      match Digest64.ofBytesAt? bytes (offset + 1), Digest64.ofBytesAt? bytes (offset + 65) with
      | some ek, some ev => some (.differentLeaf ek ev, offset + 129)
      | _, _ => none
    else none
  else none

def encodeNonInclusionProof (p : NonInclusionProof) : ByteArray :=
  nonInclusionHeader ++ p.key.toBytes ++ encodeSteps p.steps ++ encodeNonInclusionWitness p.witness

def decodeNonInclusionProof? (bytes : ByteArray) : Option NonInclusionProof :=
  match Ix.TagRegistry.peekHeader bytes with
  | .ok h =>
    if h.tag == .hcbptNonInclusionProof && h.version? == none && h.payloadOffset == 2 then
      match Digest64.ofBytesAt? bytes 2, decodeStepsAt? bytes 66 with
      | some k, some (steps, off1) =>
        match decodeNonInclusionWitnessAt? bytes off1 with
        | some (w, offEnd) =>
          if offEnd == bytes.size then some ⟨k, steps, w⟩ else none
        | none => none
      | _, _ => none
    else none
  | .error _ => none

def encodePrefixListingWitness : PrefixListingWitness → ByteArray
  | .emptyTrie => ByteArray.mk #[0x00]
  | .divergedBranch rem lh rh =>
    ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes ++ rh.toBytes
  | .nonMatchingLeaf k v =>
    ByteArray.mk #[0x02] ++ k.toBytes ++ v.toBytes
  | .matchingSubtree n =>
    ByteArray.mk #[0x03] ++ encodeNode n

def decodePrefixListingWitnessAt? (bytes : ByteArray) (offset : Nat) :
    Option (PrefixListingWitness × Nat) :=
  if h : offset < bytes.size then
    let tag := bytes[offset]'h
    if tag = 0x00 then
      some (.emptyTrie, offset + 1)
    else if tag = 0x01 then
      match decodeBitsAt? bytes (offset + 1) with
      | none => none
      | some (rem, off1) =>
        match Digest64.ofBytesAt? bytes off1, Digest64.ofBytesAt? bytes (off1 + 64) with
        | some lh, some rh => some (.divergedBranch rem lh rh, off1 + 128)
        | _, _ => none
    else if tag = 0x02 then
      match Digest64.ofBytesAt? bytes (offset + 1), Digest64.ofBytesAt? bytes (offset + 65) with
      | some k, some v => some (.nonMatchingLeaf k v, offset + 129)
      | _, _ => none
    else if tag = 0x03 then
      match decodeNodeAt? 513 bytes (offset + 1) with
      | some (n, off1) => some (.matchingSubtree n, off1)
      | none => none
    else none
  else none

def encodePrefixListingProof (p : PrefixListingProof) : ByteArray :=
  prefixListingHeader ++ encodeBits p.queryPrefix ++ encodeSteps p.steps ++
    encodePrefixListingWitness p.witness

def decodePrefixListingProof? (bytes : ByteArray) : Option PrefixListingProof :=
  match Ix.TagRegistry.peekHeader bytes with
  | .ok h =>
    if h.tag == .hcbptPrefixListingProof && h.version? == none && h.payloadOffset == 2 then
      match decodeBitsAt? bytes 2 with
      | some (q, off1) =>
        match decodeStepsAt? bytes off1 with
        | some (steps, off2) =>
          match decodePrefixListingWitnessAt? bytes off2 with
          | some (w, offEnd) =>
            if offEnd == bytes.size then some ⟨q, steps, w⟩ else none
          | none => none
        | none => none
      | none => none
    else none
  | .error _ => none

/-! ## Pure Proofs: Keys, Trie Invariants, Proofs & Wire Codecs -/

theorem keyBits_length (k : Digest64) : (keyBits k).length = 512 := by
  simp [keyBits]

theorem keyBits_getElem (k : Digest64) (i : Nat) (hi : i < 512) :
    (keyBits k)[i]'(by rw [keyBits_length]; exact hi) = keyBit k i := by
  simp [keyBits]

private theorem keyBit_eq_implies_keyByte_eq (k1 k2 : Digest64) (bIdx : Nat) (_hb : bIdx < 64)
    (h : ∀ j < 8, keyBit k1 (bIdx * 8 + j) = keyBit k2 (bIdx * 8 + j)) :
    keyByte k1 bIdx = keyByte k2 bIdx := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 8
  · have hj := h (7 - t) (by omega)
    unfold keyBit at hj
    have hd : (bIdx * 8 + (7 - t)) / 8 = bIdx := by omega
    have hm : (bIdx * 8 + (7 - t)) % 8 = 7 - t := by omega
    have hs : (7 - (7 - t)).toUInt8 = t.toUInt8 := by congr 1; omega
    rw [hd, hm, hs] at hj
    have hbit : ∀ b : UInt8,
        ((b >>> t.toUInt8) &&& 1 == 1) = b.toNat.testBit t := by
      intro b
      have hsh : t.toUInt8.toNat % 8 = t := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t < 256), Nat.mod_eq_of_lt ht]
      have hval : ((b >>> t.toUInt8) &&& 1).toNat = (b.toNat / 2 ^ t) % 2 := by
        rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow]
        change (b.toNat / 2 ^ t) &&& 1 = (b.toNat / 2 ^ t) % 2
        rw [Nat.and_one_is_mod]
      have htb : b.toNat.testBit t = ((b.toNat / 2 ^ t) % 2 == 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases hmod : (b.toNat / 2 ^ t) % 2 with
        | zero => simp
        | succ n =>
          have hn0 : n = 0 := by have := Nat.mod_lt (b.toNat / 2 ^ t) (by omega : 0 < 2); omega
          subst hn0; simp
      rw [htb]
      cases hmod : (b.toNat / 2 ^ t) % 2 with
      | zero =>
        have : (b >>> t.toUInt8) &&& 1 ≠ 1 := by
          intro heq; have := congrArg UInt8.toNat heq; rw [hval, hmod] at this; cases this
        simp [this]
      | succ n =>
        have hn0 : n = 0 := by
          have := Nat.mod_lt (b.toNat / 2 ^ t) (by omega : 0 < 2); omega
        subst hn0
        have : (b >>> t.toUInt8) &&& 1 = 1 := by
          apply UInt8.toNat_inj.mp; rw [hval, hmod]; rfl
        simp [this]
    rw [hbit, hbit] at hj
    exact hj
  · have hge : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (keyByte k1 bIdx).toNat_lt_size hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (keyByte k2 bIdx).toNat_lt_size hge)]

private theorem keyByte_eq_implies_keyWord_eq (k1 k2 : Digest64) (wIdx : Nat) (_hw : wIdx < 8)
    (h : ∀ j < 8, keyByte k1 (wIdx * 8 + j) = keyByte k2 (wIdx * 8 + j)) :
    keyWord k1 wIdx = keyWord k2 wIdx := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 64
  · have hj := h (t / 8) (by omega)
    unfold keyByte at hj
    have hd : (wIdx * 8 + t / 8) / 8 = wIdx := by omega
    have hm : (wIdx * 8 + t / 8) % 8 = t / 8 := by omega
    rw [hd, hm] at hj
    have hnat := congrArg (fun b : UInt8 => b.toNat.testBit (t % 8)) hj
    have hsh_lt : t / 8 * 8 < 64 := by omega
    have hsh : (t / 8 * 8).toUInt64.toNat % 64 = t / 8 * 8 := by
      simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t / 8 * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt hsh_lt]
    have ht8 : t % 8 < 8 := Nat.mod_lt t (by omega)
    have hside : ∀ w : UInt64,
        (w >>> (t / 8 * 8).toUInt64).toUInt8.toNat.testBit (t % 8) = w.toNat.testBit t := by
      intro w
      rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow,
          UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow,
          Nat.testBit_div_two_pow]
      simp only [ht8, decide_true, Bool.true_and]
      congr 1; omega
    rw [hside, hside] at hnat
    exact hnat
  · have hge : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (keyWord k1 wIdx).toNat_lt_size hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (keyWord k2 wIdx).toNat_lt_size hge)]

/-- Canonical 512-bit expansion `keyBits` is strictly injective. -/
theorem keyBits_inj {k1 k2 : Digest64} (h : keyBits k1 = keyBits k2) : k1 = k2 := by
  have hbit : ∀ i < 512, keyBit k1 i = keyBit k2 i := by
    intro i hi
    have h1 := congrArg (fun xs => xs[i]?.getD false) h
    have hget : ∀ k, (keyBits k)[i]?.getD false = keyBit k i := by
      intro k
      have hlen : i < (keyBits k).length := by rw [keyBits_length]; exact hi
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, keyBits_getElem k i hi]
    rw [hget, hget] at h1
    exact h1
  have hbyte : ∀ bIdx < 64, keyByte k1 bIdx = keyByte k2 bIdx := by
    intro bIdx hb
    exact keyBit_eq_implies_keyByte_eq k1 k2 bIdx hb fun j hj => hbit (bIdx * 8 + j) (by omega)
  have hword : ∀ wIdx < 8, keyWord k1 wIdx = keyWord k2 wIdx := by
    intro wIdx hw
    exact keyByte_eq_implies_keyWord_eq k1 k2 wIdx hw fun j hj => hbyte (wIdx * 8 + j) (by omega)
  cases k1; cases k2
  simp only [Digest64.mk.injEq]
  exact ⟨hword 0 (by omega), hword 1 (by omega), hword 2 (by omega), hword 3 (by omega),
         hword 4 (by omega), hword 5 (by omega), hword 6 (by omega), hword 7 (by omega)⟩

/-! ### Prefix-Split & `matchPrefixAt` Lemmas -/

private theorem digest64_beq_iff (a b : Digest64) : (a == b) = true ↔ a = b := by
  cases a; cases b
  unfold BEq.beq instBEqDigest64 instBEqDigest64.beq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem digest64_beq_self (a : Digest64) : (a == a) = true :=
  (digest64_beq_iff a a).mpr rfl

private theorem digest64_beq_false {a b : Digest64} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd ((digest64_beq_iff a b).mp hb) h

private theorem isPrefixOf_append_cons_iff {α : Type} [BEq α] [LawfulBEq α]
    (a : List α) (x : α) (b : List α) :
    (a ++ [x]).isPrefixOf b = true ↔
      a.isPrefixOf b = true ∧ ∃ rest, b.drop a.length = x :: rest := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [List.isPrefixOf]
    | cons y ys =>
      change (x == y && [].isPrefixOf ys) = true ↔ true = true ∧ ∃ rest, y :: ys = x :: rest
      change (x == y && true) = true ↔ true = true ∧ ∃ rest, y :: ys = x :: rest
      simp only [Bool.and_true, beq_iff_eq, true_and]
      constructor
      · intro h; exact ⟨ys, by rw [h]⟩
      · rintro ⟨_, h⟩; injection h with h1 _; exact h1.symm
  | cons u us ih =>
    cases b with
    | nil => simp [List.isPrefixOf]
    | cons y ys =>
      simp only [List.cons_append, List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq,
        List.length_cons, List.drop_succ_cons]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨h1, h2⟩ := (ih ys).mp h
        exact ⟨⟨rfl, h1⟩, h2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩
        exact ⟨rfl, (ih ys).mpr ⟨h1, h2⟩⟩

private theorem isPrefixOf_iff_append {α : Type} [BEq α] [LawfulBEq α] (p xs : List α) :
    p.isPrefixOf xs = true ↔ ∃ rest, xs = p ++ rest := by
  induction p generalizing xs with
  | nil => simp [List.isPrefixOf]
  | cons a as ih =>
    cases xs with
    | nil => simp [List.isPrefixOf]
    | cons x xs' =>
      simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq, List.cons_append]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨rest, hr⟩ := (ih xs').mp h
        exact ⟨rest, by rw [hr]⟩
      · rintro ⟨rest, hr⟩
        injection hr with h1 h2
        exact ⟨h1.symm, (ih xs').mpr ⟨rest, h2⟩⟩

private theorem isPrefixOf_append_iff_drop {α : Type} [BEq α] [LawfulBEq α] (pref p xs : List α) :
    (pref ++ p).isPrefixOf xs = true ↔
      pref.isPrefixOf xs = true ∧ p.isPrefixOf (xs.drop pref.length) = true := by
  rw [isPrefixOf_iff_append, isPrefixOf_iff_append, isPrefixOf_iff_append]
  constructor
  · rintro ⟨rest, h⟩
    refine ⟨⟨p ++ rest, by rw [h, List.append_assoc]⟩, ⟨rest, by rw [h, List.append_assoc, List.drop_left]⟩⟩
  · rintro ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    rw [hr1, List.drop_left] at hr2
    exact ⟨r2, by rw [hr1, hr2, List.append_assoc]⟩

private theorem splitPrefix_spec (a b : List Bool) :
    let (c, ra, rb) := splitPrefix a b
    a = c ++ ra ∧ b = c ++ rb ∧
    (ra = [] ∨ rb = [] ∨ ∃ x y ra' rb', ra = x :: ra' ∧ rb = y :: rb' ∧ x ≠ y) := by
  induction a generalizing b with
  | nil => simp [splitPrefix]
  | cons x xs ih =>
    cases b with
    | nil => simp [splitPrefix]
    | cons y ys =>
      unfold splitPrefix
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte]
        have h := ih ys
        rcases hsp : splitPrefix xs ys with ⟨c, ra, rb⟩
        rw [hsp] at h
        obtain ⟨ha, hb, hdis⟩ := h
        exact ⟨by simp [ha], by simp [hb], hdis⟩
      · have hne : (x == y) = false := by simp [hxy]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append, true_and]
        exact Or.inr (Or.inr ⟨x, y, xs, ys, rfl, rfl, hxy⟩)

private theorem splitPrefix_diff_of_eq_len {a b : List Bool}
    (hlen : a.length = b.length) (hne : a ≠ b) :
    ∃ c x y ra rb, splitPrefix a b = (c, x :: ra, y :: rb) ∧ x ≠ y ∧ c.length < a.length := by
  have hspec := splitPrefix_spec a b
  rcases hsp : splitPrefix a b with ⟨c, ra, rb⟩
  rw [hsp] at hspec
  obtain ⟨ha, hb, hdis⟩ := hspec
  have hral : ra.length = rb.length := by
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hb
    simp [List.length_append] at h1 h2
    omega
  rcases hdis with rfl | rfl | ⟨x, y, ra', rb', rfl, rfl, hxy⟩
  · have : rb = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hral; omega)
    subst this; exact absurd (by rw [ha, hb]) hne
  · have : ra = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hral; omega)
    subst this; exact absurd (by rw [ha, hb]) hne
  · refine ⟨c, x, y, ra', rb', rfl, hxy, ?_⟩
    have := congrArg List.length ha
    simp [List.length_append] at this
    omega

private theorem splitPrefix_of_lt_len {p q : List Bool} (hlt : p.length < q.length) :
    (∃ c, splitPrefix p q = (c, [], q.drop p.length) ∧ p = c) ∨
    (∃ c x y rp rq, splitPrefix p q = (c, x :: rp, y :: rq) ∧ x ≠ y ∧ c.length < p.length) := by
  have hspec := splitPrefix_spec p q
  rcases hsp : splitPrefix p q with ⟨c, rp, rq⟩
  rw [hsp] at hspec
  obtain ⟨hp, hq, hdis⟩ := hspec
  have hlen1 := congrArg List.length hp
  have hlen2 := congrArg List.length hq
  simp only [List.length_append] at hlen1 hlen2
  rcases hdis with rfl | rfl | ⟨x, y, rp', rq', rfl, rfl, hxy⟩
  · left
    refine ⟨c, ?_, by simpa using hp⟩
    have hpc : p = c := by simpa using hp
    subst hpc
    rw [hq, List.drop_left]
  · simp only [List.length_nil] at hlen2; omega
  · right
    simp only [List.length_cons] at hlen1 hlen2
    exact ⟨c, x, y, rp', rq', rfl, hxy, by omega⟩

private theorem keyBits_drop_cons (k : Digest64) (i : Nat) (hi : i < 512) :
    (keyBits k).drop i = keyBit k i :: (keyBits k).drop (i + 1) := by
  have hlen : i < (keyBits k).length := by rw [keyBits_length]; exact hi
  exact (List.drop_eq_getElem_cons hlen).trans
    (congrArg (· :: (keyBits k).drop (i + 1)) (keyBits_getElem k i hi))

private theorem keyBits_drop_drop (k : Digest64) (a b : Nat) :
    ((keyBits k).drop a).drop b = (keyBits k).drop (a + b) :=
  List.drop_drop

private theorem matchPrefixAt_eq_isPrefixOf (p : List Bool) (k : Digest64) (depth : Nat)
    (hbound : depth + p.length ≤ 512) :
    matchPrefixAt p k depth = p.isPrefixOf ((keyBits k).drop depth) := by
  induction p generalizing depth with
  | nil => simp [matchPrefixAt, List.isPrefixOf]
  | cons b rest ih =>
    have hd : depth < 512 := by simp at hbound; omega
    rw [keyBits_drop_cons k depth hd]
    unfold matchPrefixAt
    simp only [hd, decide_true, Bool.true_and, List.isPrefixOf_cons_cons]
    by_cases heq : keyBit k depth = b
    · rw [heq]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
      exact ih (depth + 1) (by simp at hbound; omega)
    · have hf1 : (keyBit k depth == b) = false := by simp [heq]
      have hf2 : (b == keyBit k depth) = false := by simp [Ne.symm heq]
      simp [hf1, hf2]

private theorem isPrefixOf_drop_branch {pref p : List Bool} {k : Digest64}
    (hp : pref.isPrefixOf (keyBits k) = true)
    (hlt : pref.length + p.length < 512)
    (hm : matchPrefixAt p k pref.length = true) :
    (pref ++ p ++ [keyBit k (pref.length + p.length)]).isPrefixOf (keyBits k) = true := by
  have hm' : p.isPrefixOf ((keyBits k).drop pref.length) = true := by
    rw [← matchPrefixAt_eq_isPrefixOf p k pref.length (by omega)]; exact hm
  have hpp : (pref ++ p).isPrefixOf (keyBits k) = true :=
    (isPrefixOf_append_iff_drop pref p (keyBits k)).mpr ⟨hp, hm'⟩
  rw [isPrefixOf_append_cons_iff]
  refine ⟨hpp, (keyBits k).drop (pref.length + p.length + 1), ?_⟩
  rw [List.length_append, keyBits_drop_cons k (pref.length + p.length) hlt]

private theorem not_isPrefixOf_of_matchPrefixAt_false {pref p : List Bool} {k : Digest64}
    (hlt : pref.length + p.length < 512)
    (hm : matchPrefixAt p k pref.length = false) :
    (pref ++ p).isPrefixOf (keyBits k) = false := by
  cases h : (pref ++ p).isPrefixOf (keyBits k) with
  | false => rfl
  | true =>
    have h2 := ((isPrefixOf_append_iff_drop pref p (keyBits k)).mp h).2
    rw [← matchPrefixAt_eq_isPrefixOf p k pref.length (by omega), hm] at h2
    cases h2

private theorem drop_pref_cons_of_branch {pref p : List Bool} {k : Digest64} {b : Bool}
    (h : (pref ++ p ++ [b]).isPrefixOf (keyBits k) = true) :
    keyBit k (pref.length + p.length) = b := by
  obtain ⟨rest, hr⟩ := (isPrefixOf_iff_append _ _).mp h
  have hidx : pref.length + p.length < 512 := by
    have := congrArg List.length hr
    rw [keyBits_length] at this
    simp [List.length_append] at this
    omega
  rw [← keyBits_getElem k (pref.length + p.length) hidx]
  have hlen : pref.length + p.length < (pref ++ p ++ [b] ++ rest).length := by
    rw [← hr, keyBits_length]; exact hidx
  have heq : (keyBits k)[pref.length + p.length]'(by rw [keyBits_length]; exact hidx) =
      (pref ++ p ++ [b] ++ rest)[pref.length + p.length]'hlen := by
    congr 1
  rw [heq]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp [List.getElem_append_right]

private theorem isPrefixOf_false_of_diff_bit {pref p : List Bool} {k : Digest64} {b : Bool}
    (h : (pref ++ p ++ [b]).isPrefixOf (keyBits k) = true)
    (hother : keyBit k (pref.length + p.length) = !b) : False := by
  have heq := drop_pref_cons_of_branch h
  rw [heq] at hother
  cases b <;> simp at hother

/-! ### `WF` Preservation & Lookup Theorems -/

theorem get_empty (k : Digest64) : get empty k = none := rfl

private theorem branchTwoLeaves_wf {pref : List Bool} {k1 v1 k2 v2 : Digest64}
    (hp1 : pref.isPrefixOf (keyBits k1) = true)
    (hp2 : pref.isPrefixOf (keyBits k2) = true)
    (hne : k1 ≠ k2) :
    WFSub pref (branchTwoLeaves pref.length k1 v1 k2 v2) := by
  have hr1_len : ((keyBits k1).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hr2_len : ((keyBits k2).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hneq_rem : (keyBits k1).drop pref.length ≠ (keyBits k2).drop pref.length := by
    intro heq
    obtain ⟨a1, ha1⟩ := (isPrefixOf_iff_append _ _).mp hp1
    obtain ⟨a2, ha2⟩ := (isPrefixOf_iff_append _ _).mp hp2
    rw [ha1, List.drop_left] at heq
    rw [ha2, List.drop_left] at heq
    exact hne (keyBits_inj (by rw [ha1, ha2, heq]))
  obtain ⟨c, b1, b2, r1, r2, hsp, hbne, hclt⟩ :=
    splitPrefix_diff_of_eq_len (by rw [hr1_len, hr2_len]) hneq_rem
  have hspec := splitPrefix_spec ((keyBits k1).drop pref.length) ((keyBits k2).drop pref.length)
  rw [hsp] at hspec
  obtain ⟨hk1d, hk2d, _⟩ := hspec
  have hp1c : (pref ++ c ++ [b1]).isPrefixOf (keyBits k1) = true := by
    obtain ⟨a1, ha1⟩ := (isPrefixOf_iff_append _ _).mp hp1
    rw [ha1, List.drop_left] at hk1d
    exact (isPrefixOf_iff_append _ _).mpr ⟨r1, by rw [ha1, hk1d]; simp [List.append_assoc]⟩
  have hp2c : (pref ++ c ++ [b2]).isPrefixOf (keyBits k2) = true := by
    obtain ⟨a2, ha2⟩ := (isPrefixOf_iff_append _ _).mp hp2
    rw [ha2, List.drop_left] at hk2d
    exact (isPrefixOf_iff_append _ _).mpr ⟨r2, by rw [ha2, hk2d]; simp [List.append_assoc]⟩
  unfold branchTwoLeaves
  rw [hsp]
  cases b1 <;> cases b2
  · exact absurd rfl hbne
  · exact ⟨by omega, hp1c, hp2c⟩
  · exact ⟨by omega, hp2c, hp1c⟩
  · exact absurd rfl hbne

private theorem insertSub_wf {pref : List Bool} {n : Node} {k v : Digest64}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf (keyBits k) = true) :
    WFSub pref (insertSub pref.length n k v) := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf ek ev =>
    unfold insertSub
    by_cases heq : ek = k
    · subst heq; simp only [digest64_beq_self, ↓reduceIte]; exact hpref
    · rw [digest64_beq_false heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact branchTwoLeaves_wf hwf hpref heq
  | branch p l r ihl ihr =>
    obtain ⟨hlt, hl, hr⟩ := hwf
    have hplen : p.length < ((keyBits k).drop pref.length).length := by
      rw [List.length_drop, keyBits_length]; omega
    unfold insertSub
    dsimp only
    rcases splitPrefix_of_lt_len hplen with ⟨c, hsp, hpc⟩ | ⟨c, pb, kb, pRest, kRest, hsp, hbne, hclt⟩
    · rw [hsp]
      subst hpc
      have hspec := splitPrefix_spec p ((keyBits k).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨_, hkdrop, _⟩ := hspec
      have hcons := keyBits_drop_cons k (pref.length + p.length) hlt
      rw [keyBits_drop_drop, hcons]
      have hsub_pref : (pref ++ p ++ [keyBit k (pref.length + p.length)]).isPrefixOf (keyBits k) = true := by
        have : p.isPrefixOf ((keyBits k).drop pref.length) = true :=
          (isPrefixOf_iff_append _ _).mpr ⟨((keyBits k).drop pref.length).drop p.length, hkdrop⟩
        rw [isPrefixOf_append_cons_iff]
        refine ⟨(isPrefixOf_append_iff_drop pref p (keyBits k)).mpr ⟨hpref, this⟩,
          (keyBits k).drop (pref.length + p.length + 1), ?_⟩
        rw [List.length_append, hcons]
      cases hbit : keyBit k (pref.length + p.length) with
      | false =>
        have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        refine ⟨hlt, ?_, hr⟩
        rw [hbit] at hsub_pref
        have hi := ihl hl hsub_pref
        rw [hlen] at hi; exact hi
      | true =>
        have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        refine ⟨hlt, hl, ?_⟩
        rw [hbit] at hsub_pref
        have hi := ihr hr hsub_pref
        rw [hlen] at hi; exact hi
    · rw [hsp]
      have hspec := splitPrefix_spec p ((keyBits k).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨hp_eq, hk_eq, _⟩ := hspec
      have hp_k : (pref ++ c ++ [kb]).isPrefixOf (keyBits k) = true := by
        obtain ⟨ak, hak⟩ := (isPrefixOf_iff_append _ _).mp hpref
        rw [hak, List.drop_left] at hk_eq
        exact (isPrefixOf_iff_append _ _).mpr ⟨kRest, by rw [hak, hk_eq]; simp [List.append_assoc]⟩
      have hbranch_eq_l : pref ++ c ++ [pb] ++ pRest ++ [false] = pref ++ p ++ [false] := by
        rw [hp_eq]; simp [List.append_assoc]
      have hbranch_eq_r : pref ++ c ++ [pb] ++ pRest ++ [true] = pref ++ p ++ [true] := by
        rw [hp_eq]; simp [List.append_assoc]
      have hlen_old : (pref ++ c ++ [pb]).length + pRest.length < 512 := by
        have := congrArg List.length hp_eq
        simp [List.length_append] at this ⊢
        omega
      have hold_wf : WFSub (pref ++ c ++ [pb]) (.branch pRest l r) :=
        ⟨hlen_old, hbranch_eq_l ▸ hl, hbranch_eq_r ▸ hr⟩
      cases pb <;> cases kb
      · exact absurd rfl hbne
      · exact ⟨by omega, hold_wf, hp_k⟩
      · exact ⟨by omega, hp_k, hold_wf⟩
      · exact absurd rfl hbne

/-- Inserting any `(k, v)` preserves the canonical `WF` invariant. -/
theorem insert_wf {n : Node} (hn : WF n) (k v : Digest64) : WF (insert n k v) := by
  rcases hn with rfl | hsub
  · exact Or.inr (by change [].isPrefixOf (keyBits k) = true; rfl)
  · exact Or.inr (insertSub_wf hsub rfl)

private theorem getAt_branchTwoLeaves_self {pref : List Bool} {k1 v1 k2 v2 : Digest64}
    (hp1 : pref.isPrefixOf (keyBits k1) = true)
    (hp2 : pref.isPrefixOf (keyBits k2) = true)
    (hne : k1 ≠ k2) :
    getAt pref.length (branchTwoLeaves pref.length k1 v1 k2 v2) k2 = some v2 := by
  have hwf := branchTwoLeaves_wf (v1 := v1) (v2 := v2) hp1 hp2 hne
  have hr1_len : ((keyBits k1).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hr2_len : ((keyBits k2).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hneq_rem : (keyBits k1).drop pref.length ≠ (keyBits k2).drop pref.length := by
    intro heq
    obtain ⟨a1, ha1⟩ := (isPrefixOf_iff_append _ _).mp hp1
    obtain ⟨a2, ha2⟩ := (isPrefixOf_iff_append _ _).mp hp2
    rw [ha1, List.drop_left] at heq; rw [ha2, List.drop_left] at heq
    exact hne (keyBits_inj (by rw [ha1, ha2, heq]))
  obtain ⟨c, b1, b2, r1, r2, hsp, hbne, hclt⟩ :=
    splitPrefix_diff_of_eq_len (by rw [hr1_len, hr2_len]) hneq_rem
  have hspec := splitPrefix_spec ((keyBits k1).drop pref.length) ((keyBits k2).drop pref.length)
  rw [hsp] at hspec
  obtain ⟨_, hk2d, _⟩ := hspec
  have hmp : matchPrefixAt c k2 pref.length = true := by
    rw [matchPrefixAt_eq_isPrefixOf c k2 pref.length (by omega), hk2d]
    exact (isPrefixOf_iff_append _ _).mpr ⟨b2 :: r2, rfl⟩
  have hbit : keyBit k2 (pref.length + c.length) = b2 := by
    obtain ⟨a2, ha2⟩ := (isPrefixOf_iff_append _ _).mp hp2
    rw [ha2, List.drop_left] at hk2d
    exact drop_pref_cons_of_branch (pref := pref) (p := c)
      ((isPrefixOf_iff_append _ _).mpr ⟨r2, by rw [ha2, hk2d]; simp [List.append_assoc]⟩)
  unfold branchTwoLeaves at *
  rw [hsp]
  cases b1 <;> cases b2
  · exact absurd rfl hbne
  · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit, digest64_beq_self]
  · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit, digest64_beq_self]
  · exact absurd rfl hbne

private theorem getAt_branchTwoLeaves_other {pref : List Bool} {k1 v1 k2 v2 k : Digest64}
    (hp1 : pref.isPrefixOf (keyBits k1) = true)
    (hp2 : pref.isPrefixOf (keyBits k2) = true)
    (hne : k1 ≠ k2) (hnek : k2 ≠ k) :
    getAt pref.length (branchTwoLeaves pref.length k1 v1 k2 v2) k =
      getAt pref.length (.leaf k1 v1) k := by
  have hr1_len : ((keyBits k1).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hr2_len : ((keyBits k2).drop pref.length).length = 512 - pref.length := by
    rw [List.length_drop, keyBits_length]
  have hneq_rem : (keyBits k1).drop pref.length ≠ (keyBits k2).drop pref.length := by
    intro heq
    obtain ⟨a1, ha1⟩ := (isPrefixOf_iff_append _ _).mp hp1
    obtain ⟨a2, ha2⟩ := (isPrefixOf_iff_append _ _).mp hp2
    rw [ha1, List.drop_left] at heq; rw [ha2, List.drop_left] at heq
    exact hne (keyBits_inj (by rw [ha1, ha2, heq]))
  obtain ⟨c, b1, b2, r1, r2, hsp, hbne, hclt⟩ :=
    splitPrefix_diff_of_eq_len (by rw [hr1_len, hr2_len]) hneq_rem
  have hspec := splitPrefix_spec ((keyBits k1).drop pref.length) ((keyBits k2).drop pref.length)
  rw [hsp] at hspec
  obtain ⟨hk1d, _, _⟩ := hspec
  unfold branchTwoLeaves
  rw [hsp]
  by_cases hkk1 : k1 = k
  · subst hkk1
    have hmp : matchPrefixAt c k1 pref.length = true := by
      rw [matchPrefixAt_eq_isPrefixOf c k1 pref.length (by omega), hk1d]
      exact (isPrefixOf_iff_append _ _).mpr ⟨b1 :: r1, rfl⟩
    have hbit : keyBit k1 (pref.length + c.length) = b1 := by
      obtain ⟨a1, ha1⟩ := (isPrefixOf_iff_append _ _).mp hp1
      rw [ha1, List.drop_left] at hk1d
      exact drop_pref_cons_of_branch (pref := pref) (p := c)
        ((isPrefixOf_iff_append _ _).mpr ⟨r1, by rw [ha1, hk1d]; simp [List.append_assoc]⟩)
    cases b1 <;> cases b2
    · exact absurd rfl hbne
    · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit]
    · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit]
    · exact absurd rfl hbne
  · have hne1 : (k1 == k) = false := digest64_beq_false hkk1
    have hne2 : (k2 == k) = false := digest64_beq_false hnek
    have hget_leaf : getAt pref.length (.leaf k1 v1) k = none := by
      simp [getAt, hne1]
    rw [hget_leaf]
    cases b1 <;> cases b2
    · exact absurd rfl hbne
    · simp only [Bool.false_eq_true, ↓reduceIte, getAt]
      by_cases hc : pref.length + c.length < 512 ∧ matchPrefixAt c k pref.length = true
      · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte]
        cases keyBit k (pref.length + c.length) <;> simp [hne1, hne2]
      · have hf : (decide (pref.length + c.length < 512) && matchPrefixAt c k pref.length) = false := by
          cases h1 : decide (pref.length + c.length < 512) with
          | false => rfl
          | true =>
            cases h2 : matchPrefixAt c k pref.length with
            | false => rfl
            | true => exact absurd ⟨of_decide_eq_true h1, h2⟩ hc
        simp [hf]
    · simp only [↓reduceIte, getAt]
      by_cases hc : pref.length + c.length < 512 ∧ matchPrefixAt c k pref.length = true
      · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte]
        cases keyBit k (pref.length + c.length) <;> simp [hne1, hne2]
      · have hf : (decide (pref.length + c.length < 512) && matchPrefixAt c k pref.length) = false := by
          cases h1 : decide (pref.length + c.length < 512) with
          | false => rfl
          | true =>
            cases h2 : matchPrefixAt c k pref.length with
            | false => rfl
            | true => exact absurd ⟨of_decide_eq_true h1, h2⟩ hc
        simp [hf]
    · exact absurd rfl hbne

private theorem getAt_insertSub_self {pref : List Bool} {n : Node} {k v : Digest64}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf (keyBits k) = true) :
    getAt pref.length (insertSub pref.length n k v) k = some v := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf ek ev =>
    unfold insertSub
    by_cases heq : ek = k
    · subst heq; simp [getAt, digest64_beq_self]
    · rw [digest64_beq_false heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact getAt_branchTwoLeaves_self hwf hpref heq
  | branch p l r ihl ihr =>
    obtain ⟨hlt, hl, hr⟩ := hwf
    have hplen : p.length < ((keyBits k).drop pref.length).length := by
      rw [List.length_drop, keyBits_length]; omega
    unfold insertSub
    dsimp only
    rcases splitPrefix_of_lt_len hplen with ⟨c, hsp, hpc⟩ | ⟨c, pb, kb, pRest, kRest, hsp, hbne, hclt⟩
    · rw [hsp]; subst hpc
      have hspec := splitPrefix_spec p ((keyBits k).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨_, hkdrop, _⟩ := hspec
      have hmp : matchPrefixAt p k pref.length = true := by
        rw [matchPrefixAt_eq_isPrefixOf p k pref.length (by omega), hkdrop]
        exact (isPrefixOf_iff_append _ _).mpr ⟨((keyBits k).drop pref.length).drop p.length, rfl⟩
      have hcons := keyBits_drop_cons k (pref.length + p.length) hlt
      rw [keyBits_drop_drop, hcons]
      have hsub_pref := isPrefixOf_drop_branch hpref hlt hmp
      cases hbit : keyBit k (pref.length + p.length) with
      | false =>
        have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        simp only [Bool.false_eq_true, ↓reduceIte, getAt, hlt, hmp, hbit, decide_true, Bool.and_self]
        rw [hbit] at hsub_pref
        have hi := ihl hl hsub_pref
        rw [hlen] at hi; exact hi
      | true =>
        have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        simp only [↓reduceIte, getAt, hlt, hmp, hbit, decide_true, Bool.and_self]
        rw [hbit] at hsub_pref
        have hi := ihr hr hsub_pref
        rw [hlen] at hi; exact hi
    · rw [hsp]
      have hspec := splitPrefix_spec p ((keyBits k).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨_, hk_eq, _⟩ := hspec
      have hmp : matchPrefixAt c k pref.length = true := by
        rw [matchPrefixAt_eq_isPrefixOf c k pref.length (by omega), hk_eq]
        exact (isPrefixOf_iff_append _ _).mpr ⟨kb :: kRest, rfl⟩
      have hbit : keyBit k (pref.length + c.length) = kb := by
        obtain ⟨ak, hak⟩ := (isPrefixOf_iff_append _ _).mp hpref
        rw [hak, List.drop_left] at hk_eq
        exact drop_pref_cons_of_branch (pref := pref) (p := c)
          ((isPrefixOf_iff_append _ _).mpr ⟨kRest, by rw [hak, hk_eq]; simp [List.append_assoc]⟩)
      cases pb <;> cases kb
      · exact absurd rfl hbne
      · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit, digest64_beq_self]
      · simp [getAt, show pref.length + c.length < 512 by omega, hmp, hbit, digest64_beq_self]
      · exact absurd rfl hbne

/-- Looking up a freshly inserted key returns its value. -/
theorem get_insert_self {n : Node} (hn : WF n) (k v : Digest64) :
    get (insert n k v) k = some v := by
  rcases hn with rfl | hsub
  · simp [insert, insertSub, get, getAt, digest64_beq_self]
  · exact getAt_insertSub_self hsub rfl

private theorem getAt_insertSub_ne {pref : List Bool} {n : Node} {k1 k2 v : Digest64}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf (keyBits k1) = true) (hne : k1 ≠ k2) :
    getAt pref.length (insertSub pref.length n k1 v) k2 = getAt pref.length n k2 := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf ek ev =>
    unfold insertSub
    by_cases heq : ek = k1
    · subst heq
      simp [getAt, digest64_beq_self, digest64_beq_false hne]
    · rw [digest64_beq_false heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact getAt_branchTwoLeaves_other hwf hpref heq hne
  | branch p l r ihl ihr =>
    obtain ⟨hlt, hl, hr⟩ := hwf
    have hplen : p.length < ((keyBits k1).drop pref.length).length := by
      rw [List.length_drop, keyBits_length]; omega
    unfold insertSub
    dsimp only
    rcases splitPrefix_of_lt_len hplen with ⟨c, hsp, hpc⟩ | ⟨c, pb, kb, pRest, kRest, hsp, hbne, hclt⟩
    · rw [hsp]; subst hpc
      have hspec := splitPrefix_spec p ((keyBits k1).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨_, hk1drop, _⟩ := hspec
      have hmp1 : matchPrefixAt p k1 pref.length = true := by
        rw [matchPrefixAt_eq_isPrefixOf p k1 pref.length (by omega), hk1drop]
        exact (isPrefixOf_iff_append _ _).mpr ⟨((keyBits k1).drop pref.length).drop p.length, rfl⟩
      have hcons := keyBits_drop_cons k1 (pref.length + p.length) hlt
      rw [keyBits_drop_drop, hcons]
      have hsub_pref := isPrefixOf_drop_branch hpref hlt hmp1
      cases hbit : keyBit k1 (pref.length + p.length) with
      | false =>
        have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        simp only [Bool.false_eq_true, ↓reduceIte, getAt]
        by_cases hm2 : matchPrefixAt p k2 pref.length = true
        · simp only [hlt, hm2, decide_true, Bool.and_self, ↓reduceIte]
          cases keyBit k2 (pref.length + p.length) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hbit] at hsub_pref
            have hi := ihl hl hsub_pref
            rw [hlen] at hi; exact hi
          | true => simp
        · have hf : matchPrefixAt p k2 pref.length = false := by
            cases h : matchPrefixAt p k2 pref.length with
            | false => rfl
            | true => exact absurd h hm2
          simp [hf]
      | true =>
        have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        simp only [↓reduceIte, getAt]
        by_cases hm2 : matchPrefixAt p k2 pref.length = true
        · simp only [hlt, hm2, decide_true, Bool.and_self, ↓reduceIte]
          cases keyBit k2 (pref.length + p.length) with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            rw [hbit] at hsub_pref
            have hi := ihr hr hsub_pref
            rw [hlen] at hi; exact hi
        · have hf : matchPrefixAt p k2 pref.length = false := by
            cases h : matchPrefixAt p k2 pref.length with
            | false => rfl
            | true => exact absurd h hm2
          simp [hf]
    · rw [hsp]
      have hspec := splitPrefix_spec p ((keyBits k1).drop pref.length)
      rw [hsp] at hspec
      obtain ⟨hp_eq, hk1_eq, _⟩ := hspec
      have hmp_split : ∀ (_m : Nat),
          matchPrefixAt p k2 pref.length =
            (matchPrefixAt c k2 pref.length &&
             (decide (pref.length + c.length < 512) &&
              (keyBit k2 (pref.length + c.length) == pb) &&
              matchPrefixAt pRest k2 (pref.length + c.length + 1))) := by
        intro _
        rw [matchPrefixAt_eq_isPrefixOf p k2 pref.length (by omega),
            matchPrefixAt_eq_isPrefixOf c k2 pref.length (by omega),
            matchPrefixAt_eq_isPrefixOf pRest k2 (pref.length + c.length + 1) (by
              have := congrArg List.length hp_eq; simp [List.length_append] at this; omega)]
        rw [hp_eq]
        have hltc : pref.length + c.length < 512 := by omega
        simp only [hltc, decide_true, Bool.true_and]
        by_cases hcp : c.isPrefixOf ((keyBits k2).drop pref.length) = true
        · obtain ⟨rest, hrest⟩ := (isPrefixOf_iff_append _ _).mp hcp
          have hcons : ((keyBits k2).drop pref.length).drop c.length =
              keyBit k2 (pref.length + c.length) :: (keyBits k2).drop (pref.length + c.length + 1) := by
            rw [keyBits_drop_drop, keyBits_drop_cons k2 (pref.length + c.length) hltc]
          rw [hrest, List.drop_left] at hcons
          rw [hrest, hcons]
          have hcp' : c.isPrefixOf (c ++ keyBit k2 (pref.length + c.length) :: (keyBits k2).drop (pref.length + c.length + 1)) = true :=
            (isPrefixOf_iff_append _ _).mpr ⟨_, rfl⟩
          rw [hcp']
          simp only [Bool.true_and]
          cases hbr : (keyBit k2 (pref.length + c.length) == pb) with
          | false =>
            have hneq : pb ≠ keyBit k2 (pref.length + c.length) := by
              intro h; rw [h] at hbr; simp at hbr
            simp only [Bool.false_and]
            cases hpre : (c ++ pb :: pRest).isPrefixOf (c ++ keyBit k2 (pref.length + c.length) :: (keyBits k2).drop (pref.length + c.length + 1)) with
            | false => rfl
            | true =>
              obtain ⟨r, hr'⟩ := (isPrefixOf_iff_append _ _).mp hpre
              rw [List.append_assoc] at hr'
              have hcancel := List.append_cancel_left hr'
              exact absurd (List.cons.inj hcancel).1.symm hneq
          | true =>
            have heq : keyBit k2 (pref.length + c.length) = pb := beq_iff_eq.mp hbr
            rw [heq]
            simp only [Bool.true_and]
            cases hm3 : pRest.isPrefixOf ((keyBits k2).drop (pref.length + c.length + 1)) with
            | false =>
              cases hpre : (c ++ pb :: pRest).isPrefixOf (c ++ pb :: (keyBits k2).drop (pref.length + c.length + 1)) with
              | false => rfl
              | true =>
                obtain ⟨r, hr'⟩ := (isPrefixOf_iff_append _ _).mp hpre
                rw [List.append_assoc] at hr'
                have h3 := (List.cons.inj (List.append_cancel_left hr')).2
                have := (isPrefixOf_iff_append _ _).mpr ⟨r, h3⟩
                rw [hm3] at this; cases this
            | true =>
              obtain ⟨r, hr'⟩ := (isPrefixOf_iff_append _ _).mp hm3
              exact (isPrefixOf_iff_append _ _).mpr ⟨r, by rw [hr']; simp [List.append_assoc]⟩
        · have hcf : c.isPrefixOf ((keyBits k2).drop pref.length) = false := by
            cases h : c.isPrefixOf ((keyBits k2).drop pref.length) with
            | false => rfl
            | true => exact absurd h hcp
          rw [hcf]
          simp only [Bool.false_and]
          have hpre_eq : (c ++ pb :: pRest).isPrefixOf ((keyBits k2).drop pref.length) = false := by
            cases hpre : (c ++ pb :: pRest).isPrefixOf ((keyBits k2).drop pref.length) with
            | false => rfl
            | true =>
              obtain ⟨r, hr'⟩ := (isPrefixOf_iff_append _ _).mp hpre
              have hc' : c.isPrefixOf ((keyBits k2).drop pref.length) = true :=
                (isPrefixOf_iff_append c ((keyBits k2).drop pref.length)).mpr
                  ⟨pb :: pRest ++ r, by rw [hr']; simp [List.append_assoc]⟩
              rw [hcf] at hc'; cases hc'
          exact hpre_eq
      have hidx_eq : pref.length + c.length + 1 + pRest.length = pref.length + p.length := by
        have := congrArg List.length hp_eq
        simp [List.length_append] at this
        omega
      have hltc : pref.length + c.length < 512 := by omega
      have hne12 : (k1 == k2) = false := digest64_beq_false hne
      have hmp_p := hmp_split 0
      cases pb <;> cases kb
      · exact absurd rfl hbne
      · simp only [Bool.false_eq_true, ↓reduceIte, getAt, hltc, decide_true, Bool.true_and, hne12,
          hmp_p, hlt, hidx_eq]
        cases hmc : matchPrefixAt c k2 pref.length with
        | false => simp
        | true =>
          cases hbk : keyBit k2 (pref.length + c.length) with
          | false => simp
          | true => simp
      · simp only [↓reduceIte, getAt, hltc, decide_true, Bool.true_and, hne12,
          hmp_p, hlt, hidx_eq]
        cases hmc : matchPrefixAt c k2 pref.length with
        | false => simp
        | true =>
          cases hbk : keyBit k2 (pref.length + c.length) with
          | false => simp
          | true => simp
      · exact absurd rfl hbne

/-- Inserting `k1` leaves lookups of any distinct key `k2 ≠ k1` unchanged. -/
theorem get_insert_ne {n : Node} (hn : WF n) {k1 k2 : Digest64} (v : Digest64) (hne : k1 ≠ k2) :
    get (insert n k1 v) k2 = get n k2 := by
  rcases hn with rfl | hsub
  · simp [insert, insertSub, get, getAt, digest64_beq_false hne]
  · exact getAt_insertSub_ne hsub rfl hne

/-! ### Merkle Proof Completeness & Soundness Theorems -/

private theorem proveInclusionAux_sound {pref : List Bool} {n : Node} {k : Digest64}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf (keyBits k) = true) :
    ∀ {v steps}, proveInclusionAux pref.length n k = some (v, steps) →
      getAt pref.length n k = some v ∧
      validSteps steps = true ∧
      (pref ++ pathBits steps).isPrefixOf (keyBits k) = true ∧
      computePath steps (leafHash k v) = nodeHash n := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf ek ev =>
    intro v steps h
    unfold proveInclusionAux at h
    by_cases heq : ek = k
    · subst heq
      simp only [digest64_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [getAt, digest64_beq_self], rfl, by simpa [pathBits] using hpref, rfl⟩
    · rw [digest64_beq_false heq] at h; cases h
  | branch p l r ihl ihr =>
    intro v steps h
    obtain ⟨hlt, hl, hr⟩ := hwf
    unfold proveInclusionAux at h
    by_cases hc : pref.length + p.length < 512 ∧ matchPrefixAt p k pref.length = true
    · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte] at h
      have hsub_pref := isPrefixOf_drop_branch hpref hlt hc.2
      cases hbit : keyBit k (pref.length + p.length) with
      | false =>
        simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : proveInclusionAux (pref.length + p.length + 1) l k with
        | none => rw [hrec] at h; cases h
        | some pr =>
          obtain ⟨v', rest⟩ := pr
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
            rw [List.length_append, List.length_append, List.length_singleton]
          rw [← hlen] at hrec
          rw [hbit] at hsub_pref
          obtain ⟨hget, hval, hpp, hcmp⟩ := ihl hl hsub_pref hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [getAt, hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, hbit, Bool.false_eq_true]
            rw [← hlen]; exact hget
          · unfold validSteps at hval ⊢
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hval⟩
          · simpa [pathBits, List.append_assoc] using hpp
          · simp [computePath, hcmp, nodeHash]
      | true =>
        simp only [hbit, ↓reduceIte] at h
        cases hrec : proveInclusionAux (pref.length + p.length + 1) r k with
        | none => rw [hrec] at h; cases h
        | some pr =>
          obtain ⟨v', rest⟩ := pr
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
            rw [List.length_append, List.length_append, List.length_singleton]
          rw [← hlen] at hrec
          rw [hbit] at hsub_pref
          obtain ⟨hget, hval, hpp, hcmp⟩ := ihr hr hsub_pref hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [getAt, hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, hbit]
            rw [← hlen]; exact hget
          · unfold validSteps at hval ⊢
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hval⟩
          · simpa [pathBits, List.append_assoc] using hpp
          · simp [computePath, hcmp, nodeHash]
    · have hcond : (decide (pref.length + p.length < 512) && matchPrefixAt p k pref.length) = false := by
        cases h1 : decide (pref.length + p.length < 512) with
        | false => rfl
        | true =>
          cases h2 : matchPrefixAt p k pref.length with
          | false => rfl
          | true => exact absurd ⟨of_decide_eq_true h1, h2⟩ hc
      dsimp only at h
      rw [hcond] at h; cases h

private theorem proveInclusionAux_isSome_of_getAt {pref : List Bool} {n : Node} {k v : Digest64}
    (hget : getAt pref.length n k = some v) :
    ∃ steps, proveInclusionAux pref.length n k = some (v, steps) := by
  induction n generalizing pref with
  | empty => simp [getAt] at hget
  | leaf ek ev =>
    unfold getAt at hget
    by_cases heq : ek = k
    · subst heq
      rw [digest64_beq_self] at hget
      simp only [↓reduceIte, Option.some.injEq] at hget
      subst hget
      exact ⟨[], by simp [proveInclusionAux, digest64_beq_self]⟩
    · rw [digest64_beq_false heq] at hget; simp at hget
  | branch p l r ihl ihr =>
    unfold getAt at hget
    by_cases hc : pref.length + p.length < 512 ∧ matchPrefixAt p k pref.length = true
    · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte] at hget
      cases hbit : keyBit k (pref.length + p.length) with
      | false =>
        simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hget
        have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        rw [← hlen] at hget
        obtain ⟨rest, hrec⟩ := ihl hget
        rw [hlen] at hrec
        exact ⟨⟨p, false, nodeHash r⟩ :: rest, by
          simp [proveInclusionAux, hc.1, hc.2, hbit, hrec]⟩
      | true =>
        simp only [hbit, ↓reduceIte] at hget
        have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        rw [← hlen] at hget
        obtain ⟨rest, hrec⟩ := ihr hget
        rw [hlen] at hrec
        exact ⟨⟨p, true, nodeHash l⟩ :: rest, by
          simp [proveInclusionAux, hc.1, hc.2, hbit, hrec]⟩
    · have hcond : (decide (pref.length + p.length < 512) && matchPrefixAt p k pref.length) = false := by
        cases h1 : decide (pref.length + p.length < 512) with
        | false => rfl
        | true =>
          cases h2 : matchPrefixAt p k pref.length with
          | false => rfl
          | true => exact absurd ⟨of_decide_eq_true h1, h2⟩ hc
      dsimp only at hget
      rw [hcond] at hget; cases hget

/-- For any `WF` trie and any present key `k` (`get n k = some v`), `proveInclusion n k`
succeeds and returns a proof verifying against `root n`. -/
theorem verifyInclusion_proveInclusion {n : Node} (hn : WF n) {k v : Digest64}
    (hget : get n k = some v) :
    ∃ p, proveInclusion n k = some p ∧ p.key = k ∧ p.value = v ∧
      verifyInclusion (root n) p = true := by
  rcases hn with rfl | hsub
  · simp [get, getAt] at hget
  · obtain ⟨steps, hpr⟩ := proveInclusionAux_isSome_of_getAt (pref := []) hget
    obtain ⟨_, hval, hpp, hcmp⟩ := proveInclusionAux_sound hsub rfl hpr
    have hpr0 : proveInclusionAux 0 n k = some (v, steps) := hpr
    refine ⟨⟨k, v, steps⟩, by simp [proveInclusion, hpr0], rfl, rfl, ?_⟩
    unfold verifyInclusion
    have hbeq : (computePath steps (leafHash k v) == nodeHash n) = true := by
      rw [hcmp]; exact digest64_beq_self _
    have hpp' : (pathBits steps).isPrefixOf (keyBits k) = true := by
      simpa using hpp
    change (validSteps steps && (pathBits steps).isPrefixOf (keyBits k) &&
      (computePath steps (leafHash k v) == nodeHash n)) = true
    rw [hval, hpp', hbeq]; rfl

private theorem proveNonInclusionAux_of_getAt_none {pref : List Bool} {n : Node} {k : Digest64}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf (keyBits k) = true)
    (hget : getAt pref.length n k = none) :
    ∃ steps w, proveNonInclusionAux pref.length n k = some (steps, w) ∧
      validSteps steps = true ∧
      match w with
      | .emptyTrie => False
      | .divergedBranch rem lh rh =>
        (pref ++ pathBits steps).isPrefixOf (keyBits k) = true ∧
        !rem.isEmpty = true ∧
        (pref ++ pathBits steps).length + rem.length < 512 ∧
        ((pref ++ pathBits steps) ++ rem).isPrefixOf (keyBits k) = false ∧
        computePath steps (branchHash rem lh rh) = nodeHash n
      | .differentLeaf ek ev =>
        (pref ++ pathBits steps).isPrefixOf (keyBits k) = true ∧
        (pref ++ pathBits steps).isPrefixOf (keyBits ek) = true ∧
        ek ≠ k ∧
        computePath steps (leafHash ek ev) = nodeHash n := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf ek ev =>
    unfold getAt at hget
    by_cases heq : ek = k
    · subst heq; rw [digest64_beq_self] at hget; simp at hget
    · have hf : (ek == k) = false := digest64_beq_false heq
      refine ⟨[], .differentLeaf ek ev, by simp [proveNonInclusionAux, hf], rfl, ?_⟩
      exact ⟨by rw [pathBits, List.append_nil]; exact hpref,
             by rw [pathBits, List.append_nil]; exact hwf, heq, rfl⟩
  | branch p l r ihl ihr =>
    obtain ⟨hlt, hl, hr⟩ := hwf
    unfold getAt at hget
    by_cases hm : matchPrefixAt p k pref.length = true
    · simp only [hlt, hm, decide_true, Bool.and_self, ↓reduceIte] at hget
      have hsub_pref := isPrefixOf_drop_branch hpref hlt hm
      cases hbit : keyBit k (pref.length + p.length) with
      | false =>
        simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hget
        have hlen : (pref ++ p ++ [false]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        rw [← hlen] at hget
        rw [hbit] at hsub_pref
        obtain ⟨rest, w, hrec, hval, hw⟩ := ihl hl hsub_pref hget
        rw [hlen] at hrec
        refine ⟨⟨p, false, nodeHash r⟩ :: rest, w,
          by simp [proveNonInclusionAux, hlt, hm, hbit, hrec], ?_, ?_⟩
        · unfold validSteps at hval ⊢
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, hval⟩
        · cases w with
          | emptyTrie => exact hw
          | divergedBranch rem lh rh =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := hw
            exact ⟨by simpa [pathBits, List.append_assoc] using h1, h2,
                   by simpa [pathBits, List.append_assoc] using h3,
                   by simpa [pathBits, List.append_assoc] using h4,
                   by simp [computePath, h5, nodeHash]⟩
          | differentLeaf ek ev =>
            obtain ⟨h1, h2, h3, h4⟩ := hw
            exact ⟨by simpa [pathBits, List.append_assoc] using h1,
                   by simpa [pathBits, List.append_assoc] using h2, h3,
                   by simp [computePath, h4, nodeHash]⟩
      | true =>
        simp only [hbit, ↓reduceIte] at hget
        have hlen : (pref ++ p ++ [true]).length = pref.length + p.length + 1 := by
          rw [List.length_append, List.length_append, List.length_singleton]
        rw [← hlen] at hget
        rw [hbit] at hsub_pref
        obtain ⟨rest, w, hrec, hval, hw⟩ := ihr hr hsub_pref hget
        rw [hlen] at hrec
        refine ⟨⟨p, true, nodeHash l⟩ :: rest, w,
          by simp [proveNonInclusionAux, hlt, hm, hbit, hrec], ?_, ?_⟩
        · unfold validSteps at hval ⊢
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, hval⟩
        · cases w with
          | emptyTrie => exact hw
          | divergedBranch rem lh rh =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := hw
            exact ⟨by simpa [pathBits, List.append_assoc] using h1, h2,
                   by simpa [pathBits, List.append_assoc] using h3,
                   by simpa [pathBits, List.append_assoc] using h4,
                   by simp [computePath, h5, nodeHash]⟩
          | differentLeaf ek ev =>
            obtain ⟨h1, h2, h3, h4⟩ := hw
            exact ⟨by simpa [pathBits, List.append_assoc] using h1,
                   by simpa [pathBits, List.append_assoc] using h2, h3,
                   by simp [computePath, h4, nodeHash]⟩
    · have hmf : matchPrefixAt p k pref.length = false := by
        cases h : matchPrefixAt p k pref.length <;> simp_all
      have hne : p ≠ [] := by intro hnil; subst hnil; simp [matchPrefixAt] at hmf
      have hrem_ne : !p.isEmpty = true := by cases p with | nil => contradiction | cons _ _ => rfl
      have hnp := not_isPrefixOf_of_matchPrefixAt_false hlt hmf
      refine ⟨[], .divergedBranch p (nodeHash l) (nodeHash r),
        by simp [proveNonInclusionAux, hlt, hmf], rfl, ?_⟩
      exact ⟨by simpa [pathBits] using hpref, hrem_ne, by simpa [pathBits] using hlt,
             by simpa [pathBits] using hnp, rfl⟩

/-- For any `WF` trie and any absent key `k` (`get n k = none`), `proveNonInclusion n k`
succeeds and returns a proof verifying against `root n`. -/
theorem verifyNonInclusion_proveNonInclusion {n : Node} (hn : WF n) {k : Digest64}
    (hget : get n k = none) :
    ∃ p, proveNonInclusion n k = some p ∧ p.key = k ∧
      verifyNonInclusion (root n) p = true := by
  rcases hn with rfl | hsub
  · refine ⟨⟨k, [], .emptyTrie⟩, rfl, rfl, ?_⟩
    simp [verifyNonInclusion, validSteps, root, nodeHash, digest64_beq_self]
  · obtain ⟨steps, w, hpr, hval, hw⟩ :=
      proveNonInclusionAux_of_getAt_none (pref := []) hsub rfl hget
    have hpr0 : proveNonInclusionAux 0 n k = some (steps, w) := hpr
    refine ⟨⟨k, steps, w⟩, by simp [proveNonInclusion, hpr0], rfl, ?_⟩
    unfold verifyNonInclusion
    rw [hval]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | emptyTrie => exact False.elim hw
    | divergedBranch rem lh rh =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hw
      have hbeq : (computePath steps (branchHash rem lh rh) == nodeHash n) = true := by
        rw [h5]; exact digest64_beq_self _
      have h2' : (!rem.isEmpty) = true := by
        cases rem with
        | nil => simp at h2
        | cons _ _ => rfl
      change ((pathBits steps).isPrefixOf (keyBits k) && !rem.isEmpty &&
        decide ((pathBits steps).length + rem.length < 512) &&
        !((pathBits steps ++ rem).isPrefixOf (keyBits k)) &&
        (computePath steps (branchHash rem lh rh) == nodeHash n)) = true
      rw [show (pathBits steps).isPrefixOf (keyBits k) = true by simpa using h1,
          h2',
          show decide ((pathBits steps).length + rem.length < 512) = true by
            rw [List.nil_append] at h3; exact decide_eq_true h3,
          show (pathBits steps ++ rem).isPrefixOf (keyBits k) = false by simpa using h4,
          hbeq]
      rfl
    | differentLeaf ek ev =>
      obtain ⟨h1, h2, h3, h4⟩ := hw
      have hbeq : (computePath steps (leafHash ek ev) == nodeHash n) = true := by
        rw [h4]; exact digest64_beq_self _
      have hbne : (ek != k) = true := by
        change (!(ek == k)) = true; rw [digest64_beq_false h3]; rfl
      change ((pathBits steps).isPrefixOf (keyBits k) &&
        (pathBits steps).isPrefixOf (keyBits ek) &&
        (ek != k) &&
        (computePath steps (leafHash ek ev) == nodeHash n)) = true
      rw [show (pathBits steps).isPrefixOf (keyBits k) = true by simpa using h1,
          show (pathBits steps).isPrefixOf (keyBits ek) = true by simpa using h2,
          hbne, hbeq]
      rfl

private theorem wfSubBool_of_WFSub {pref : List Bool} {n : Node} (h : WFSub pref n) :
    wfSubBool pref n = true := by
  induction n generalizing pref with
  | empty => exact False.elim h
  | leaf k v => exact h
  | branch p l r ihl ihr =>
    obtain ⟨hlt, hl, hr⟩ := h
    unfold wfSubBool
    rw [show decide (pref.length + p.length < 512) = true by simp [hlt], ihl hl, ihr hr]
    rfl

private theorem provePrefixListingAux_sound {pref q : List Bool} {n : Node}
    (hwf : WFSub pref n) (hpref : pref.isPrefixOf q = true) (hq : q.length ≤ 512) :
    let (steps, w) := provePrefixListingAux pref n q
    validSteps steps = true ∧
    match w with
    | .emptyTrie => False
    | .divergedBranch rem lh rh =>
      (pref ++ pathBits steps).isPrefixOf q = true ∧
      !rem.isEmpty = true ∧
      (pref ++ pathBits steps).length + rem.length < 512 ∧
      ((pref ++ pathBits steps) ++ rem).isPrefixOf q = false ∧
      q.isPrefixOf ((pref ++ pathBits steps) ++ rem) = false ∧
      computePath steps (branchHash rem lh rh) = nodeHash n
    | .nonMatchingLeaf k v =>
      (pref ++ pathBits steps).isPrefixOf q = true ∧
      (pref ++ pathBits steps).isPrefixOf (keyBits k) = true ∧
      q.isPrefixOf (keyBits k) = false ∧
      computePath steps (leafHash k v) = nodeHash n
    | .matchingSubtree subtree =>
      (pref ++ pathBits steps).isPrefixOf q = true ∧
      (match subtree with
       | .empty => False
       | .leaf k _ => q.isPrefixOf (keyBits k) = true ∧ wfSubBool (pref ++ pathBits steps) subtree = true
       | .branch bp _ _ => q.isPrefixOf ((pref ++ pathBits steps) ++ bp) = true ∧
           wfSubBool (pref ++ pathBits steps) subtree = true) ∧
      computePath steps (nodeHash subtree) = nodeHash n := by
  induction n generalizing pref with
  | empty => exact False.elim hwf
  | leaf k v =>
    unfold provePrefixListingAux
    by_cases hqm : q.isPrefixOf (keyBits k) = true
    · simp only [hqm, ↓reduceIte]
      exact ⟨rfl, by simpa [pathBits] using hpref,
        ⟨trivial, by rw [pathBits, List.append_nil]; exact wfSubBool_of_WFSub hwf⟩, rfl⟩
    · have hqf : q.isPrefixOf (keyBits k) = false := by
        cases h : q.isPrefixOf (keyBits k) <;> simp_all
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, by simpa [pathBits] using hpref,
        by rw [pathBits, List.append_nil]; exact hwf, trivial, rfl⟩
  | branch p l r ihl ihr =>
    have hwf_br : WFSub pref (.branch p l r) := hwf
    obtain ⟨hlt, hl, hr⟩ := hwf
    unfold provePrefixListingAux
    by_cases hq_full : q.isPrefixOf (pref ++ p) = true
    · simp only [hq_full, ↓reduceIte]
      exact ⟨rfl, by simpa [pathBits] using hpref,
        ⟨by rw [pathBits, List.append_nil]; exact hq_full,
         by rw [pathBits, List.append_nil]; exact wfSubBool_of_WFSub hwf_br⟩, rfl⟩
    · have hq_full_f : q.isPrefixOf (pref ++ p) = false := by
        cases h : q.isPrefixOf (pref ++ p) <;> simp_all
      simp only [hq_full_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hfull_q : (pref ++ p).isPrefixOf q = true
      · simp only [hfull_q, ↓reduceIte]
        obtain ⟨rest, hr_eq⟩ := (isPrefixOf_iff_append _ _).mp hfull_q
        rw [hr_eq, List.drop_left]
        cases rest with
        | nil =>
          simp only [List.append_nil] at hr_eq
          subst hr_eq
          exact ⟨rfl, by simp [pathBits, hpref],
            ⟨by simp [pathBits],
             by rw [pathBits, List.append_nil]; exact wfSubBool_of_WFSub hwf_br⟩, rfl⟩
        | cons b bs =>
          have hsub_q : (pref ++ p ++ [b]).isPrefixOf q = true :=
            (isPrefixOf_iff_append _ _).mpr ⟨bs, by rw [hr_eq]; simp [List.append_assoc]⟩
          cases b with
          | false =>
            have hrec := ihl hl hsub_q
            rw [hr_eq] at hrec
            rcases hpr : provePrefixListingAux (pref ++ p ++ [false]) l (pref ++ p ++ false :: bs) with ⟨rsteps, rw'⟩
            rw [hpr] at hrec
            obtain ⟨hval, hw⟩ := hrec
            refine ⟨?_, ?_⟩
            · unfold validSteps at hval ⊢
              simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by omega, hval⟩
            · cases rw' with
              | emptyTrie => exact hw
              | divergedBranch rem lh rh =>
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
                exact ⟨by simpa [pathBits, List.append_assoc] using h1, h2,
                       by simpa [pathBits, List.append_assoc] using h3,
                       by simpa [pathBits, List.append_assoc] using h4,
                       by simpa [pathBits, List.append_assoc] using h5,
                       by simp [computePath, h6, nodeHash]⟩
              | nonMatchingLeaf k v =>
                obtain ⟨h1, h2, h3, h4⟩ := hw
                exact ⟨by simpa [pathBits, List.append_assoc] using h1,
                       by simpa [pathBits, List.append_assoc] using h2, h3,
                       by simp [computePath, h4, nodeHash]⟩
              | matchingSubtree sub =>
                obtain ⟨h1, h2, h3⟩ := hw
                refine ⟨by simpa [pathBits, List.append_assoc] using h1, ?_,
                        by simp [computePath, h3, nodeHash]⟩
                cases sub with
                | empty => exact h2
                | leaf k v =>
                  obtain ⟨ha, hb⟩ := h2
                  exact ⟨ha, by simpa [pathBits, List.append_assoc] using hb⟩
                | branch bp bl br =>
                  obtain ⟨ha, hb⟩ := h2
                  exact ⟨by simpa [pathBits, List.append_assoc] using ha,
                         by simpa [pathBits, List.append_assoc] using hb⟩
          | true =>
            have hrec := ihr hr hsub_q
            rw [hr_eq] at hrec
            rcases hpr : provePrefixListingAux (pref ++ p ++ [true]) r (pref ++ p ++ true :: bs) with ⟨rsteps, rw'⟩
            rw [hpr] at hrec
            obtain ⟨hval, hw⟩ := hrec
            refine ⟨?_, ?_⟩
            · unfold validSteps at hval ⊢
              simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by omega, hval⟩
            · cases rw' with
              | emptyTrie => exact hw
              | divergedBranch rem lh rh =>
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
                exact ⟨by simpa [pathBits, List.append_assoc] using h1, h2,
                       by simpa [pathBits, List.append_assoc] using h3,
                       by simpa [pathBits, List.append_assoc] using h4,
                       by simpa [pathBits, List.append_assoc] using h5,
                       by simp [computePath, h6, nodeHash]⟩
              | nonMatchingLeaf k v =>
                obtain ⟨h1, h2, h3, h4⟩ := hw
                exact ⟨by simpa [pathBits, List.append_assoc] using h1,
                       by simpa [pathBits, List.append_assoc] using h2, h3,
                       by simp [computePath, h4, nodeHash]⟩
              | matchingSubtree sub =>
                obtain ⟨h1, h2, h3⟩ := hw
                refine ⟨by simpa [pathBits, List.append_assoc] using h1, ?_,
                        by simp [computePath, h3, nodeHash]⟩
                cases sub with
                | empty => exact h2
                | leaf k v =>
                  obtain ⟨ha, hb⟩ := h2
                  exact ⟨ha, by simpa [pathBits, List.append_assoc] using hb⟩
                | branch bp bl br =>
                  obtain ⟨ha, hb⟩ := h2
                  exact ⟨by simpa [pathBits, List.append_assoc] using ha,
                         by simpa [pathBits, List.append_assoc] using hb⟩
      · have hfull_q_f : (pref ++ p).isPrefixOf q = false := by
          cases h : (pref ++ p).isPrefixOf q <;> simp_all
        simp only [hfull_q_f, Bool.false_eq_true, ↓reduceIte]
        have hp_ne : !p.isEmpty = true := by
          cases p with
          | nil => simp [hpref] at hfull_q_f
          | cons _ _ => rfl
        exact ⟨rfl, by simpa [pathBits] using hpref, hp_ne,
          by simpa [pathBits] using hlt,
          by simpa [pathBits] using hfull_q_f,
          by simpa [pathBits] using hq_full_f, rfl⟩

/-- For any `WF` trie and any bit prefix `q` of length `≤ 512`,
`provePrefixListing n q` verifies cleanly against `root n`. -/
theorem verifyPrefixListing_provePrefixListing {n : Node} (hn : WF n) {q : List Bool}
    (hq : q.length ≤ 512) :
    verifyPrefixListing (root n) (provePrefixListing n q) = true := by
  have hq_not_gt : decide (q.length > 512) = false := by
    simp [Nat.not_lt.mpr hq]
  rcases hn with rfl | hsub
  · simp [provePrefixListing, provePrefixListingAux, verifyPrefixListing,
      hq_not_gt, validSteps, root, nodeHash, digest64_beq_self]
  · have h := provePrefixListingAux_sound hsub (by simp [List.isPrefixOf]) hq
    unfold provePrefixListing
    rcases hpr : provePrefixListingAux [] n q with ⟨steps, w⟩
    rw [hpr] at h
    obtain ⟨hval, hw⟩ := h
    unfold verifyPrefixListing
    simp only [hq_not_gt, hval, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | emptyTrie => exact False.elim hw
    | divergedBranch rem lh rh =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
      have hbeq : (computePath steps (branchHash rem lh rh) == root n) = true := by
        rw [root, h6]; exact digest64_beq_self _
      have h2' : (!rem.isEmpty) = true := by
        cases rem with
        | nil => simp at h2
        | cons _ _ => rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨by simpa using h1, by cases rem with | nil => simp at h2 | cons _ _ => simp⟩,
        by simpa using h3⟩, by simpa using h4⟩, by simpa using h5⟩, hbeq⟩
    | nonMatchingLeaf k v =>
      obtain ⟨h1, h2, h3, h4⟩ := hw
      have hbeq : (computePath steps (leafHash k v) == root n) = true := by
        rw [root, h4]; exact digest64_beq_self _
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨⟨by simpa using h1, by simpa using h2⟩, h3⟩, hbeq⟩
    | matchingSubtree sub =>
      obtain ⟨h1, h2, h3⟩ := hw
      have hbeq : (computePath steps (nodeHash sub) == root n) = true := by
        rw [root, h3]; exact digest64_beq_self _
      simp only [Bool.and_eq_true]
      refine ⟨⟨by simpa using h1, ?_⟩, hbeq⟩
      cases sub with
      | empty => exact False.elim h2
      | leaf k v =>
        obtain ⟨ha, hb⟩ := h2
        rw [List.nil_append] at hb
        simp only [ha, hb, Bool.and_self]
      | branch bp bl br =>
        obtain ⟨ha, hb⟩ := h2
        rw [List.nil_append] at ha hb
        simp only [ha, hb, Bool.and_self]

/-! ### Wire Header & Codec Round-Trip Proofs (`F8 40`, `F8 41`, `F8 42`) -/

theorem header_f8_40 :
    Ix.TagRegistry.peekHeader inclusionHeader =
      .ok ⟨.hcbptInclusionProof, none, 2, none⟩ := by rfl

theorem header_f8_41 :
    Ix.TagRegistry.peekHeader nonInclusionHeader =
      .ok ⟨.hcbptNonInclusionProof, none, 2, none⟩ := by rfl

theorem header_f8_42 :
    Ix.TagRegistry.peekHeader prefixListingHeader =
      .ok ⟨.hcbptPrefixListingProof, none, 2, none⟩ := by rfl

private theorem ba_byte_at_append (pre mid suf : ByteArray) (i : Nat) (hi : i < mid.size) :
    byteOrZero (pre ++ mid ++ suf) (pre.size + i) = mid[i]'hi := by
  have hlen : pre.size + i < (pre ++ mid ++ suf).size := by
    simp [ByteArray.size_append]; omega
  have hpm : pre.size + i < (pre ++ mid).size := by
    rw [ByteArray.size_append]; omega
  unfold byteOrZero
  rw [dite_eq_left hlen, ByteArray.getElem_append_left hpm,
      ByteArray.getElem_append_right (by omega)]
  congr 1; omega

private theorem testBit_byte_shift32 (w : UInt32) (sh i : Nat) (hsh : sh ≤ 24) (hmod : sh % 8 = 0)
    (_hi : i < 32) :
    (((w >>> sh.toUInt32).toUInt8.toUInt32 <<< sh.toUInt32).toNat).testBit i =
      (decide (sh ≤ i ∧ i < sh + 8) && w.toNat.testBit i) := by
  have hsh_nat : sh.toUInt32.toNat = sh := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
  have hlt_pow : 2 ^ sh * (w.toNat / 2 ^ sh % 256) < 2 ^ 32 := by
    have h1 : w.toNat / 2 ^ sh % 256 < 2 ^ 8 := Nat.mod_lt _ (by omega)
    calc 2 ^ sh * (w.toNat / 2 ^ sh % 256)
        < 2 ^ sh * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos sh)
      _ = 2 ^ (sh + 8) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have hshr : (w >>> sh.toUInt32).toNat = w.toNat / 2 ^ sh := by
    simp [UInt32.toNat_shiftRight, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 32),
      Nat.shiftRight_eq_div_pow]
  have hu8 : (w >>> sh.toUInt32).toUInt8.toUInt32.toNat = w.toNat / 2 ^ sh % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, hshr]
  have hmod_eq : ((w >>> sh.toUInt32).toUInt8.toUInt32 <<< sh.toUInt32).toNat =
      (w.toNat / 2 ^ sh % 256) * 2 ^ sh := by
    rw [UInt32.toNat_shiftLeft, hu8, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 32),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt_pow)]
  rw [hmod_eq, Nat.testBit_mul_two_pow]
  by_cases hge : sh ≤ i
  · by_cases hlt : i < sh + 8
    · have his : i - sh < 8 := by omega
      simp only [hge, hlt, and_self, decide_true, Bool.true_and, Nat.testBit_mod_two_pow,
        show 256 = 2 ^ 8 by decide, his, Nat.testBit_div_two_pow]
      congr 1; omega
    · have hnis : ¬ (i - sh < 8) := by omega
      simp only [hge, hlt, and_false, decide_false, Bool.false_and]
      rw [show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
      simp [hnis]
  · simp [hge]

private theorem testBit_byte_shift64 (w : UInt64) (sh i : Nat) (hsh : sh ≤ 56) (hmod : sh % 8 = 0)
    (_hi : i < 64) :
    (((w >>> sh.toUInt64).toUInt8.toUInt64 <<< sh.toUInt64).toNat).testBit i =
      (decide (sh ≤ i ∧ i < sh + 8) && w.toNat.testBit i) := by
  have hsh_nat : sh.toUInt64.toNat = sh := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hlt_pow : 2 ^ sh * (w.toNat / 2 ^ sh % 256) < 2 ^ 64 := by
    have h1 : w.toNat / 2 ^ sh % 256 < 2 ^ 8 := Nat.mod_lt _ (by omega)
    calc 2 ^ sh * (w.toNat / 2 ^ sh % 256)
        < 2 ^ sh * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos sh)
      _ = 2 ^ (sh + 8) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hshr : (w >>> sh.toUInt64).toNat = w.toNat / 2 ^ sh := by
    simp [UInt64.toNat_shiftRight, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 64),
      Nat.shiftRight_eq_div_pow]
  have hu8 : (w >>> sh.toUInt64).toUInt8.toUInt64.toNat = w.toNat / 2 ^ sh % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, hshr]
  have hmod_eq : ((w >>> sh.toUInt64).toUInt8.toUInt64 <<< sh.toUInt64).toNat =
      (w.toNat / 2 ^ sh % 256) * 2 ^ sh := by
    rw [UInt64.toNat_shiftLeft, hu8, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt_pow)]
  rw [hmod_eq, Nat.testBit_mul_two_pow]
  by_cases hge : sh ≤ i
  · by_cases hlt : i < sh + 8
    · have his : i - sh < 8 := by omega
      simp only [hge, hlt, and_self, decide_true, Bool.true_and, Nat.testBit_mod_two_pow,
        show 256 = 2 ^ 8 by decide, his, Nat.testBit_div_two_pow]
      congr 1; omega
    · have hnis : ¬ (i - sh < 8) := by omega
      simp only [hge, hlt, and_false, decide_false, Bool.false_and]
      rw [show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
      simp [hnis]
  · simp [hge]

private theorem word32At_pushWord32_append (pre suf : ByteArray) (w : UInt32) :
    word32At (pre ++ pushWord32 ByteArray.empty w ++ suf) pre.size = w := by
  have hpw : (pushWord32 ByteArray.empty w).data.toList =
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
    simp only [pushWord32, ByteArray.push, Array.toList_push]
    rfl
  have hsz : (pushWord32 ByteArray.empty w).size = 4 := by
    change (pushWord32 ByteArray.empty w).data.size = 4
    rw [← Array.length_toList, hpw]; rfl
  have hb : ∀ k (hk : k < 4),
      byteOrZero (pre ++ pushWord32 ByteArray.empty w ++ suf) (pre.size + k) =
        ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] : List UInt8)[k]'hk := by
    intro k hk
    rw [ba_byte_at_append pre (pushWord32 ByteArray.empty w) suf k (by omega)]
    change (pushWord32 ByteArray.empty w).data.toList[k]'(by rw [hpw]; exact hk) = _
    simp only [hpw]
  unfold word32At
  rw [show pre.size = pre.size + 0 by omega, hb 0 (by omega), hb 1 (by omega),
      hb 2 (by omega), hb 3 (by omega)]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · simp only [UInt32.toNat_or, Nat.testBit_or]
    have h0 := testBit_byte_shift32 w 0  i (by omega) (by omega) hi
    have h1 := testBit_byte_shift32 w 8  i (by omega) (by omega) hi
    have h2 := testBit_byte_shift32 w 16 i (by omega) (by omega) hi
    have h3 := testBit_byte_shift32 w 24 i (by omega) (by omega) hi
    simp only [show (0 : Nat).toUInt32 = 0 by rfl, UInt32.shiftRight_zero, UInt32.shiftLeft_zero] at h0
    simp only [show (8 : Nat).toUInt32 = 8 by rfl] at h1
    simp only [show (16 : Nat).toUInt32 = 16 by rfl] at h2
    simp only [show (24 : Nat).toUInt32 = 24 by rfl] at h3
    rw [h0, h1, h2, h3]
    by_cases c0 : i < 8
    · simp [c0, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    by_cases c2 : i < 24
    · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · simp [c0, c1, c2, show 24 ≤ i by omega, hi]
  · have hge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt_lhs : ∀ x : UInt32, x.toNat.testBit i = false := fun x =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt_size hge)
    rw [hlt_lhs, hlt_lhs]

private theorem lt8_cases_h (P : ∀ k, k < 8 → Prop)
    (h0 : P 0 (by omega)) (h1 : P 1 (by omega)) (h2 : P 2 (by omega)) (h3 : P 3 (by omega))
    (h4 : P 4 (by omega)) (h5 : P 5 (by omega)) (h6 : P 6 (by omega)) (h7 : P 7 (by omega)) :
    ∀ k (hk : k < 8), P k hk
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3
  | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7
  | _ + 8, hk => absurd hk (by omega)

private theorem word64_of_bytes_eq_h (w : UInt64) :
    ((w.toUInt8).toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, Nat.testBit_or]
    have h0 := testBit_byte_shift64 w 0  i (by omega) (by omega) hi
    have h1 := testBit_byte_shift64 w 8  i (by omega) (by omega) hi
    have h2 := testBit_byte_shift64 w 16 i (by omega) (by omega) hi
    have h3 := testBit_byte_shift64 w 24 i (by omega) (by omega) hi
    have h4 := testBit_byte_shift64 w 32 i (by omega) (by omega) hi
    have h5 := testBit_byte_shift64 w 40 i (by omega) (by omega) hi
    have h6 := testBit_byte_shift64 w 48 i (by omega) (by omega) hi
    have h7 := testBit_byte_shift64 w 56 i (by omega) (by omega) hi
    simp only [show (0 : Nat).toUInt64 = 0 by rfl, UInt64.shiftRight_zero, UInt64.shiftLeft_zero] at h0
    simp only [show (8 : Nat).toUInt64 = 8 by rfl] at h1
    simp only [show (16 : Nat).toUInt64 = 16 by rfl] at h2
    simp only [show (24 : Nat).toUInt64 = 24 by rfl] at h3
    simp only [show (32 : Nat).toUInt64 = 32 by rfl] at h4
    simp only [show (40 : Nat).toUInt64 = 40 by rfl] at h5
    simp only [show (48 : Nat).toUInt64 = 48 by rfl] at h6
    simp only [show (56 : Nat).toUInt64 = 56 by rfl] at h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    by_cases c0 : i < 8
    · simp [c0, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c2 : i < 24
    · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c3 : i < 32
    · simp [c0, c1, c2, c3, show 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c4 : i < 40
    · simp [c0, c1, c2, c3, c4, show 32 ≤ i by omega,
        show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c5 : i < 48
    · simp [c0, c1, c2, c3, c4, c5, show 40 ≤ i by omega,
        show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c6 : i < 56
    · simp [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    · simp [c0, c1, c2, c3, c4, c5, c6, show 56 ≤ i by omega, hi]
  · have hge : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt_lhs : ∀ x : UInt64, x.toNat.testBit i = false := fun x =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt_size hge)
    rw [hlt_lhs, hlt_lhs]

private theorem pushWord64_toList_h (bs : ByteArray) (w : UInt64) :
    (pushWord64 bs w).data.toList = bs.data.toList ++
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
       (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  simp only [pushWord64, ByteArray.push, Array.toList_push, List.append_assoc]
  rfl

private def word64List_h (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private theorem word64List_h_length (w : UInt64) : (word64List_h w).length = 8 := rfl

private theorem word64_of_list_eq_h (ws : List UInt8) (w : UInt64)
    (hws : ws = word64List_h w)
    (bs : ByteArray) (pre suf : List UInt8)
    (hbs : bs.data.toList = pre ++ ws ++ suf) :
    word64 bs pre.length = w := by
  subst hws
  have hlen : pre.length + 8 ≤ bs.size := by
    change pre.length + 8 ≤ bs.data.size
    rw [← Array.length_toList, hbs]
    simp [word64List_h_length]
  have hb : ∀ k (hk : k < 8),
      byteOrZero bs (pre.length + k) = (word64List_h w)[k]'(by rw [word64List_h_length]; exact hk) := by
    intro k hk
    unfold byteOrZero
    rw [dite_eq_left (by omega : pre.length + k < bs.size)]
    have h1 : (pre ++ word64List_h w ++ suf)[pre.length + k]'(by simp [word64List_h_length]; omega) =
        (word64List_h w)[k]'(by rw [word64List_h_length]; exact hk) := by
      rw [List.getElem_append_left (by simp [word64List_h_length]; omega),
          List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have h2 : bs.data.toList[pre.length + k]'(by rw [hbs]; simp [word64List_h_length]; omega) =
        (pre ++ word64List_h w ++ suf)[pre.length + k]'(by simp [word64List_h_length]; omega) := by
      congr 1
    exact h2.trans h1
  unfold word64
  rw [show byteOrZero bs pre.length = byteOrZero bs (pre.length + 0) by congr 1,
      hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact word64_of_bytes_eq_h w

private theorem digest64_toBytes_words_h (d : Digest64) :
    d.toBytes.data.toList =
      word64List_h d.w0 ++ word64List_h d.w1 ++ word64List_h d.w2 ++ word64List_h d.w3 ++
      word64List_h d.w4 ++ word64List_h d.w5 ++ word64List_h d.w6 ++ word64List_h d.w7 := by
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord64_toList_h, word64List_h]
  rfl

private theorem word64At_digest_append (pre suf : ByteArray) (d : Digest64) :
    Digest64.ofBytesAt? (pre ++ d.toBytes ++ suf) pre.size = some d := by
  have hdsz : d.toBytes.size = 64 := Digest64.toBytes_size d
  have htot : pre.size + 64 ≤ (pre ++ d.toBytes ++ suf).size := by
    simp [ByteArray.size_append, hdsz]
  unfold Digest64.ofBytesAt?
  rw [ite_eq_left htot]
  have hbase : (pre ++ d.toBytes ++ suf).data.toList =
      pre.data.toList ++
      (word64List_h d.w0 ++ word64List_h d.w1 ++ word64List_h d.w2 ++ word64List_h d.w3 ++
       word64List_h d.w4 ++ word64List_h d.w5 ++ word64List_h d.w6 ++ word64List_h d.w7) ++
      suf.data.toList := by
    simp only [ByteArray.data_append, Array.toList_append, digest64_toBytes_words_h]
  have hps : pre.data.toList.length = pre.size := rfl
  have h0 : word64 (pre ++ d.toBytes ++ suf) pre.size = d.w0 := by
    have := word64_of_list_eq_h (word64List_h d.w0) d.w0 rfl (pre ++ d.toBytes ++ suf)
      pre.data.toList
      (word64List_h d.w1 ++ word64List_h d.w2 ++ word64List_h d.w3 ++ word64List_h d.w4 ++
       word64List_h d.w5 ++ word64List_h d.w6 ++ word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps] using this
  have h1 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 8) = d.w1 := by
    have := word64_of_list_eq_h (word64List_h d.w1) d.w1 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0)
      (word64List_h d.w2 ++ word64List_h d.w3 ++ word64List_h d.w4 ++
       word64List_h d.w5 ++ word64List_h d.w6 ++ word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h2 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 16) = d.w2 := by
    have := word64_of_list_eq_h (word64List_h d.w2) d.w2 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1)
      (word64List_h d.w3 ++ word64List_h d.w4 ++ word64List_h d.w5 ++
       word64List_h d.w6 ++ word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h3 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 24) = d.w3 := by
    have := word64_of_list_eq_h (word64List_h d.w3) d.w3 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1 ++ word64List_h d.w2)
      (word64List_h d.w4 ++ word64List_h d.w5 ++ word64List_h d.w6 ++
       word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h4 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 32) = d.w4 := by
    have := word64_of_list_eq_h (word64List_h d.w4) d.w4 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1 ++
       word64List_h d.w2 ++ word64List_h d.w3)
      (word64List_h d.w5 ++ word64List_h d.w6 ++ word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h5 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 40) = d.w5 := by
    have := word64_of_list_eq_h (word64List_h d.w5) d.w5 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1 ++
       word64List_h d.w2 ++ word64List_h d.w3 ++ word64List_h d.w4)
      (word64List_h d.w6 ++ word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h6 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 48) = d.w6 := by
    have := word64_of_list_eq_h (word64List_h d.w6) d.w6 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1 ++
       word64List_h d.w2 ++ word64List_h d.w3 ++ word64List_h d.w4 ++ word64List_h d.w5)
      (word64List_h d.w7 ++ suf.data.toList)
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  have h7 : word64 (pre ++ d.toBytes ++ suf) (pre.size + 56) = d.w7 := by
    have := word64_of_list_eq_h (word64List_h d.w7) d.w7 rfl (pre ++ d.toBytes ++ suf)
      (pre.data.toList ++ word64List_h d.w0 ++ word64List_h d.w1 ++
       word64List_h d.w2 ++ word64List_h d.w3 ++ word64List_h d.w4 ++
       word64List_h d.w5 ++ word64List_h d.w6)
      suf.data.toList
      (by rw [hbase]; simp [List.append_assoc])
    simpa [hps, word64List_h_length] using this
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem mask_testBit (k t : Nat) (hk : 1 ≤ k) (hk8 : k ≤ 7) (ht : t < 8) :
    (((1 : UInt8) <<< k.toUInt8) - 1).toNat.testBit t = decide (t < k) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem uint8_bit_get_eq (x : UInt8) (sh : Nat) (hsh : sh < 8) :
    ((x >>> sh.toUInt8) &&& 1 == 1) = x.toNat.testBit sh := by
  have hsh' : sh.toUInt8.toNat % 8 = sh := by
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 256), Nat.mod_eq_of_lt hsh]
  have hval : ((x >>> sh.toUInt8) &&& 1).toNat = (x.toNat / 2 ^ sh) % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hsh', Nat.shiftRight_eq_div_pow]
    change (x.toNat / 2 ^ sh) &&& 1 = (x.toNat / 2 ^ sh) % 2
    rw [Nat.and_one_is_mod]
  have htb : x.toNat.testBit sh = ((x.toNat / 2 ^ sh) % 2 == 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases hmod : (x.toNat / 2 ^ sh) % 2 with
    | zero => simp
    | succ n =>
      have hn0 : n = 0 := by have := Nat.mod_lt (x.toNat / 2 ^ sh) (by omega : 0 < 2); omega
      subst hn0; simp
  rw [htb]
  cases hmod : (x.toNat / 2 ^ sh) % 2 with
  | zero =>
    have : (x >>> sh.toUInt8) &&& 1 ≠ 1 := by
      intro heq; have := congrArg UInt8.toNat heq; rw [hval, hmod] at this; cases this
    simp [this]
  | succ n =>
    have hn0 : n = 0 := by have := Nat.mod_lt (x.toNat / 2 ^ sh) (by omega : 0 < 2); omega
    subst hn0
    have : (x >>> sh.toUInt8) &&& 1 = 1 := by
      apply UInt8.toNat_inj.mp; rw [hval, hmod]; rfl
    simp [this]

private theorem uint8_bit_and1_of_testBit (x : UInt8) (sh : Nat) (hsh : sh < 8) :
    ((x >>> sh.toUInt8) &&& 1) = if x.toNat.testBit sh then 1 else 0 := by
  have heq := uint8_bit_get_eq x sh hsh
  have hsh' : sh.toUInt8.toNat % 8 = sh := by
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 256), Nat.mod_eq_of_lt hsh]
  have hval : ((x >>> sh.toUInt8) &&& 1).toNat = (x.toNat / 2 ^ sh) % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hsh', Nat.shiftRight_eq_div_pow]
    change (x.toNat / 2 ^ sh) &&& 1 = (x.toNat / 2 ^ sh) % 2
    rw [Nat.and_one_is_mod]
  cases htb : x.toNat.testBit sh with
  | true =>
    rw [htb] at heq; exact beq_iff_eq.mp heq
  | false =>
    rw [htb] at heq
    have hlt2 : (x.toNat / 2 ^ sh) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hne1 : ((x >>> sh.toUInt8) &&& 1) ≠ 1 := by
      intro h; rw [h] at heq; cases heq
    apply UInt8.toNat_inj.mp
    rw [hval]
    have : (x.toNat / 2 ^ sh) % 2 ≠ 1 := fun h1 => hne1 (UInt8.toNat_inj.mp (by rw [hval, h1]; rfl))
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (x.toNat / 2 ^ sh) % 2 = 0
    omega

private theorem uint8_bit_get_set (cur : UInt8) (bit : Bool) (pos : Nat) (hpos : pos < 8)
    (hzero : ((cur >>> (7 - pos).toUInt8) &&& 1) = 0) :
    let cur' := if bit then cur ||| ((1 : UInt8) <<< (7 - pos).toUInt8) else cur
    (∀ j, j < pos →
      ((cur' >>> (7 - j).toUInt8) &&& 1) = ((cur >>> (7 - j).toUInt8) &&& 1)) ∧
    (((cur' >>> (7 - pos).toUInt8) &&& 1) == 1) = bit ∧
    (∀ t, t < 8 - (pos + 1) →
      ((cur' >>> t.toUInt8) &&& 1) = ((cur >>> t.toUInt8) &&& 1)) := by
  dsimp only
  have htb_mask : ∀ i, i < 8 →
      ((1 : UInt8) <<< (7 - pos).toUInt8).toNat.testBit i = decide (i = 7 - pos) := by
    intro i hi
    have hp : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 ∨ pos = 4 ∨ pos = 5 ∨ pos = 6 ∨ pos = 7 := by omega
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases bit with
  | false =>
    refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
    simp [hzero]
  | true =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [uint8_bit_and1_of_testBit _ (7 - j) (by omega),
          uint8_bit_and1_of_testBit _ (7 - j) (by omega)]
      simp only [↓reduceIte]
      rw [UInt8.toNat_or, Nat.testBit_or, htb_mask (7 - j) (by omega),
          show decide (7 - j = 7 - pos) = false by simp; omega, Bool.or_false]
    · rw [uint8_bit_get_eq _ (7 - pos) (by omega)]
      simp only [↓reduceIte]
      rw [UInt8.toNat_or, Nat.testBit_or, htb_mask (7 - pos) (by omega),
          decide_eq_true rfl, Bool.or_true]
    · intro t ht
      rw [uint8_bit_and1_of_testBit _ t (by omega),
          uint8_bit_and1_of_testBit _ t (by omega)]
      simp only [↓reduceIte]
      rw [UInt8.toNat_or, Nat.testBit_or, htb_mask t (by omega),
          show decide (t = 7 - pos) = false by simp; omega, Bool.or_false]

private theorem byteOrZero_push_lt (acc : ByteArray) (v : UInt8) (j : Nat) (hj : j < acc.size) :
    byteOrZero (acc.push v) j = byteOrZero acc j := by
  have hj1 : j < (acc.push v).size := by rw [ByteArray.size_push]; omega
  unfold byteOrZero
  rw [dite_eq_left hj1, dite_eq_left hj]
  exact Array.getElem_push_lt hj

private theorem byteOrZero_push_eq (acc : ByteArray) (v : UInt8) :
    byteOrZero (acc.push v) acc.size = v := by
  have hj : acc.size < (acc.push v).size := by rw [ByteArray.size_push]; omega
  unfold byteOrZero
  rw [dite_eq_left hj]
  change (acc.data.push v)[acc.data.size]'(by rw [Array.size_push]; omega) = v
  exact Array.getElem_push_eq

private theorem packBitsAux_inv :
    ∀ (bits : List Bool) (cur : UInt8) (pos : Nat) (acc : ByteArray),
      pos < 8 →
      (∀ t, t < 8 - pos → ((cur >>> t.toUInt8) &&& 1) = 0) →
      let out := packBitsAux bits cur pos acc
      let totalBytes := acc.size + (pos + bits.length + 7) / 8
      out.size = totalBytes ∧
      (∀ j (_hj : j < acc.size), byteOrZero out j = byteOrZero acc j) ∧
      (∀ j (_hj : j < pos),
        ((byteOrZero out acc.size >>> (7 - j).toUInt8) &&& 1) =
          ((cur >>> (7 - j).toUInt8) &&& 1)) ∧
      (∀ i (hi : i < bits.length),
        ((byteOrZero out (acc.size + (pos + i) / 8) >>> (7 - (pos + i) % 8).toUInt8) &&& 1 == 1) =
          bits[i]'hi) ∧
      (let rem := (pos + bits.length) % 8
       rem = 0 ∨
         ((byteOrZero out (totalBytes - 1)) &&& (((1 : UInt8) <<< (8 - rem).toUInt8) - 1)) = 0)
  | [], cur, pos, acc, hpos, hzero => by
    dsimp only [packBitsAux, List.length_nil, Nat.add_zero]
    by_cases hp0 : pos = 0
    · subst hp0
      simp only [↓reduceIte, Nat.add_zero, show (7 : Nat) / 8 = 0 by omega, Nat.zero_mod, true_or]
      exact ⟨trivial, fun _ _ => trivial, fun _ h => absurd h (by omega),
        fun _ h => absurd h (by omega), trivial⟩
    · have hdiv : (pos + 7) / 8 = 1 := by omega
      simp only [hp0, ↓reduceIte, hdiv]
      refine ⟨by rw [ByteArray.size_push], ?_, ?_, fun _ h => absurd h (by omega), ?_⟩
      · intro j hj; exact byteOrZero_push_lt acc cur j hj
      · intro j hj; rw [byteOrZero_push_eq]
      · right
        have hrem : pos % 8 = pos := Nat.mod_eq_of_lt hpos
        rw [hrem, show acc.size + 1 - 1 = acc.size by omega, byteOrZero_push_eq]
        apply UInt8.toNat_inj.mp
        apply Nat.eq_of_testBit_eq
        intro t
        by_cases ht8 : t < 8
        · rw [UInt8.toNat_and, Nat.testBit_and, mask_testBit (8 - pos) t (by omega) (by omega) ht8]
          by_cases ht : t < 8 - pos
          · have hz := hzero t ht
            have hzt : cur.toNat.testBit t = false := by
              have h1 := uint8_bit_get_eq cur t (by omega)
              rw [hz] at h1; exact h1.symm
            simp [ht, hzt]
          · simp [ht]
        · have hge : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cur &&& (((1 : UInt8) <<< (8 - pos).toUInt8) - 1)).toNat_lt_size hge)]
          exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (0 : UInt8).toNat_lt_size hge)).symm
  | b :: rest, cur, pos, acc, hpos, hzero => by
    have hcz : ((cur >>> (7 - pos).toUInt8) &&& 1) = 0 := hzero (7 - pos) (by omega)
    obtain ⟨hkeep, hself, hlow⟩ := uint8_bit_get_set cur b pos hpos hcz
    let cur' := if b then cur ||| ((1 : UInt8) <<< (7 - pos).toUInt8) else cur
    change
      let out := if pos = 7 then packBitsAux rest 0 0 (acc.push cur')
                 else packBitsAux rest cur' (pos + 1) acc
      _
    by_cases hp7 : pos = 7
    · subst hp7
      have hstep : packBitsAux (b :: rest) cur 7 acc = packBitsAux rest 0 0 (acc.push cur') := by
        simp [packBitsAux, cur']
      have ih := packBitsAux_inv rest 0 0 (acc.push cur') (by omega) (fun t _ => by
        apply UInt8.toNat_inj.mp; simp)
      dsimp only at ih
      obtain ⟨hsz, hacc, _, hbits, hpad⟩ := ih
      have htot : (acc.push cur').size + (0 + rest.length + 7) / 8 =
          acc.size + (7 + (rest.length + 1) + 7) / 8 := by
        rw [ByteArray.size_push]; omega
      rw [hstep]
      refine ⟨by rw [hsz, htot]; rfl, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hlt1 : j < (acc.push cur').size := by rw [ByteArray.size_push]; omega
        rw [hacc j hlt1, byteOrZero_push_lt acc cur' j hj]
      · intro j hj
        have hlt1 : acc.size < (acc.push cur').size := by rw [ByteArray.size_push]; omega
        rw [hacc acc.size hlt1, byteOrZero_push_eq]
        exact hkeep j hj
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero, show (7 : Nat) / 8 = 0 by omega, show (7 : Nat) % 8 = 7 by omega,
            List.getElem_cons_zero]
          have hlt1 : acc.size < (acc.push cur').size := by rw [ByteArray.size_push]; omega
          rw [hacc acc.size hlt1, byteOrZero_push_eq]
          exact hself
        | succ k =>
          have hk : k < rest.length := by simp at hi; omega
          have hb := hbits k hk
          have hidx1 : acc.size + (7 + (k + 1)) / 8 = (acc.push cur').size + (0 + k) / 8 := by
            rw [ByteArray.size_push]; omega
          have hidx2 : (7 + (k + 1)) % 8 = (0 + k) % 8 := by omega
          rw [hidx1, hidx2]
          exact hb
      · dsimp only
        rw [List.length_cons]
        have hrem : (7 + (rest.length + 1)) % 8 = (0 + rest.length) % 8 := by omega
        rw [hrem, ← htot]
        exact hpad
    · have hstep : packBitsAux (b :: rest) cur pos acc = packBitsAux rest cur' (pos + 1) acc := by
        simp [packBitsAux, cur', hp7]
      have hzero' : ∀ t, t < 8 - (pos + 1) → ((cur' >>> t.toUInt8) &&& 1) = 0 := by
        intro t ht
        rw [hlow t ht]
        exact hzero t (by omega)
      have ih := packBitsAux_inv rest cur' (pos + 1) acc (by omega) hzero'
      dsimp only at ih
      obtain ⟨hsz, hacc, hpre, hbits, hpad⟩ := ih
      have htot : acc.size + (pos + 1 + rest.length + 7) / 8 =
          acc.size + (pos + (rest.length + 1) + 7) / 8 := by omega
      rw [hstep]
      refine ⟨by simpa [htot] using hsz, hacc, ?_, ?_, ?_⟩
      · intro j hj
        rw [hpre j (by omega)]
        exact hkeep j hj
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero, show pos / 8 = 0 by omega, Nat.mod_eq_of_lt hpos,
            List.getElem_cons_zero]
          rw [hpre pos (by omega)]
          exact hself
        | succ k =>
          have hk : k < rest.length := by simp at hi; omega
          have hb := hbits k hk
          have hidx1 : pos + 1 + k = pos + (k + 1) := by omega
          simpa [hidx1] using hb
      · have hrem : (pos + 1 + rest.length) % 8 = (pos + (rest.length + 1)) % 8 := by omega
        simpa [hrem, htot] using hpad

private theorem packBits_size (bits : List Bool) :
    (packBits bits).size = (bits.length + 7) / 8 := by
  have h := (packBitsAux_inv bits 0 0 (ByteArray.emptyWithCapacity ((bits.length + 7) / 8))
    (by omega) (fun t _ => by apply UInt8.toNat_inj.mp; simp)).1
  have hemp : (ByteArray.emptyWithCapacity ((bits.length + 7) / 8)).size = 0 := rfl
  change (packBitsAux bits 0 0 (ByteArray.emptyWithCapacity ((bits.length + 7) / 8))).size = _
  rw [h, hemp]; omega

private theorem pushWord32_empty_size (w : UInt32) :
    (pushWord32 ByteArray.empty w).size = 4 := by
  unfold pushWord32
  simp only [ByteArray.size_push, ByteArray.size_empty]

private theorem decodeBitsAt_encodeBits_append (pre suf : ByteArray) (bits : List Bool)
    (hlen : bits.length ≤ 512) :
    decodeBitsAt? (pre ++ encodeBits bits ++ suf) pre.size =
      some (bits, pre.size + (encodeBits bits).size) := by
  have hpw_eq : pushWord32 (ByteArray.emptyWithCapacity 4) bits.length.toUInt32 =
      pushWord32 ByteArray.empty bits.length.toUInt32 := rfl
  have hpw_sz : (pushWord32 ByteArray.empty bits.length.toUInt32).size = 4 :=
    pushWord32_empty_size bits.length.toUInt32
  have hpk_sz : (packBits bits).size = (bits.length + 7) / 8 := packBits_size bits
  have henc_sz : (encodeBits bits).size = 4 + (bits.length + 7) / 8 := by
    unfold encodeBits; rw [hpw_eq, ByteArray.size_append, hpw_sz, hpk_sz]
  have hfull_eq : pre ++ encodeBits bits ++ suf =
      pre ++ pushWord32 ByteArray.empty bits.length.toUInt32 ++ (packBits bits ++ suf) := by
    unfold encodeBits; rw [hpw_eq]; simp [ByteArray.append_assoc]
  have hfull_eq2 : pre ++ encodeBits bits ++ suf =
      (pre ++ pushWord32 ByteArray.empty bits.length.toUInt32) ++ packBits bits ++ suf := by
    unfold encodeBits; rw [hpw_eq]; simp [ByteArray.append_assoc]
  have hsz_ge4 : ¬ (pre.size + 4 > (pre ++ encodeBits bits ++ suf).size) := by
    simp [ByteArray.size_append, henc_sz]; omega
  unfold decodeBitsAt?
  rw [ite_eq_right hsz_ge4]
  have hw32 : word32At (pre ++ encodeBits bits ++ suf) pre.size = bits.length.toUInt32 := by
    rw [hfull_eq]; exact word32At_pushWord32_append pre (packBits bits ++ suf) bits.length.toUInt32
  have htoNat : bits.length.toUInt32.toNat = bits.length := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : bits.length < 2 ^ 32)]
  rw [hw32, htoNat, ite_eq_right (by omega : ¬ (bits.length > 512))]
  unfold unpackBitsAt?
  have hsz_pk : ¬ (pre.size + 4 + (bits.length + 7) / 8 > (pre ++ encodeBits bits ++ suf).size) := by
    simp [ByteArray.size_append, henc_sz]; omega
  rw [ite_eq_right hsz_pk]
  have hinv := packBitsAux_inv bits 0 0 (ByteArray.emptyWithCapacity ((bits.length + 7) / 8))
    (by omega) (fun t _ => by apply UInt8.toNat_inj.mp; simp)
  dsimp only at hinv
  obtain ⟨_, _, _, hbits, hpad⟩ := hinv
  have hbyte_pk : ∀ j (hj : j < (bits.length + 7) / 8),
      byteOrZero (pre ++ encodeBits bits ++ suf) (pre.size + 4 + j) = byteOrZero (packBits bits) j := by
    intro j hj
    rw [hfull_eq2]
    have hpre_sz : (pre ++ pushWord32 ByteArray.empty bits.length.toUInt32).size = pre.size + 4 := by
      rw [ByteArray.size_append, hpw_sz]
    rw [← hpre_sz, ba_byte_at_append _ (packBits bits) suf j (by omega)]
    simp [byteOrZero, show j < (packBits bits).size by omega]
  have hpad_ok : (if bits.length % 8 = 0 then true
      else (byteOrZero (pre ++ encodeBits bits ++ suf) (pre.size + 4 + (bits.length + 7) / 8 - 1) &&&
        (((1 : UInt8) <<< (8 - bits.length % 8).toUInt8) - 1)) == 0) = true := by
    rcases hpad with hr0 | hmask0
    · simp only [Nat.zero_add] at hr0; simp [hr0]
    · by_cases hr0 : bits.length % 8 = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte, beq_iff_eq]
        have hpos_nb : 0 < (bits.length + 7) / 8 := by omega
        have hemp : (ByteArray.emptyWithCapacity ((bits.length + 7) / 8)).size = 0 := rfl
        rw [show pre.size + 4 + (bits.length + 7) / 8 - 1 =
              pre.size + 4 + ((bits.length + 7) / 8 - 1) by omega,
            hbyte_pk ((bits.length + 7) / 8 - 1) (by omega)]
        rw [hemp, Nat.zero_add, Nat.zero_add] at hmask0
        exact hmask0
  dsimp only
  rw [hpad_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by omega⟩
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hbyte_pk (i / 8) (by omega)]
    have hb := hbits i h2
    have hemp : (ByteArray.emptyWithCapacity ((bits.length + 7) / 8)).size = 0 := rfl
    rw [hemp, Nat.zero_add, Nat.zero_add] at hb
    exact hb

private theorem ba_push_eq_append (a : ByteArray) (b : UInt8) :
    a.push b = a ++ ByteArray.mk #[b] := by
  cases a with
  | mk data =>
    apply ByteArray.ext
    show data.push b = (ByteArray.mk data ++ ByteArray.mk #[b]).data
    rw [ByteArray.data_append]
    exact Array.push_eq_append

private theorem decodeStepAt_encodeStep_append (pre suf : ByteArray) (s : ProofStep)
    (hlen : s.prefixBits.length ≤ 512) :
    decodeStepAt? (pre ++ encodeStep s ++ suf) pre.size =
      some (s, pre.size + (encodeStep s).size) := by
  have henc_eq : encodeStep s =
      encodeBits s.prefixBits ++ ByteArray.mk #[if s.wentRight then 1 else 0] ++ s.sibling.toBytes := by
    unfold encodeStep
    rw [ba_push_eq_append]
  have hsib_sz : s.sibling.toBytes.size = 64 := Digest64.toBytes_size s.sibling
  have h1sz : (ByteArray.mk #[if s.wentRight then (1 : UInt8) else 0]).size = 1 := rfl
  have htot_sz : (encodeStep s).size = (encodeBits s.prefixBits).size + 65 := by
    rw [henc_eq, ByteArray.size_append, ByteArray.size_append, h1sz, hsib_sz]
  unfold decodeStepAt?
  have hbits_dec : decodeBitsAt? (pre ++ encodeStep s ++ suf) pre.size =
      some (s.prefixBits, pre.size + (encodeBits s.prefixBits).size) := by
    rw [henc_eq, show pre ++ (encodeBits s.prefixBits ++ ByteArray.mk #[if s.wentRight then 1 else 0] ++ s.sibling.toBytes) ++ suf =
        pre ++ encodeBits s.prefixBits ++ (ByteArray.mk #[if s.wentRight then 1 else 0] ++ s.sibling.toBytes ++ suf) by
      simp [ByteArray.append_assoc]]
    exact decodeBitsAt_encodeBits_append pre _ s.prefixBits hlen
  rw [hbits_dec]
  have hoff1_lt : pre.size + (encodeBits s.prefixBits).size < (pre ++ encodeStep s ++ suf).size := by
    simp [ByteArray.size_append, htot_sz]; omega
  dsimp only
  rw [dite_eq_left hoff1_lt]
  have hdir_byte : (pre ++ encodeStep s ++ suf)[pre.size + (encodeBits s.prefixBits).size]'hoff1_lt =
      (if s.wentRight then 1 else 0) := by
    have h1 := ba_byte_at_append (pre ++ encodeBits s.prefixBits)
      (ByteArray.mk #[if s.wentRight then 1 else 0]) (s.sibling.toBytes ++ suf) 0
      (by rw [h1sz]; omega)
    have hpre1 : (pre ++ encodeBits s.prefixBits).size = pre.size + (encodeBits s.prefixBits).size :=
      ByteArray.size_append
    rw [hpre1, Nat.add_zero] at h1
    have heq_arr : (pre ++ encodeBits s.prefixBits) ++ ByteArray.mk #[if s.wentRight then 1 else 0] ++
        (s.sibling.toBytes ++ suf) = pre ++ encodeStep s ++ suf := by
      rw [henc_eq]; simp [ByteArray.append_assoc]
    rw [heq_arr, byteOrZero, dite_eq_left hoff1_lt] at h1
    exact h1
  have hsib_dec : Digest64.ofBytesAt? (pre ++ encodeStep s ++ suf)
      (pre.size + (encodeBits s.prefixBits).size + 1) = some s.sibling := by
    have hpre2_sz : (pre ++ encodeBits s.prefixBits ++ ByteArray.mk #[if s.wentRight then 1 else 0]).size =
        pre.size + (encodeBits s.prefixBits).size + 1 := by
      rw [ByteArray.size_append, ByteArray.size_append, h1sz]
    rw [← hpre2_sz, show pre ++ encodeStep s ++ suf =
        (pre ++ encodeBits s.prefixBits ++ ByteArray.mk #[if s.wentRight then 1 else 0]) ++ s.sibling.toBytes ++ suf by
      rw [henc_eq]; simp [ByteArray.append_assoc]]
    exact word64At_digest_append _ suf s.sibling
  rw [hdir_byte, hsib_dec]
  cases s with
  | mk pb wr sib =>
    cases wr <;> simp [htot_sz, Nat.add_assoc]

private theorem decodeStepsBodyAt_encode_append :
    ∀ (steps : List ProofStep) (pre suf : ByteArray),
      (∀ s ∈ steps, s.prefixBits.length ≤ 512) →
      let body := steps.foldl (fun acc s => acc ++ encodeStep s) ByteArray.empty
      decodeStepsBodyAt? (pre ++ body ++ suf) steps.length pre.size =
        some (steps, pre.size + body.size)
  | [], pre, suf, _ => by simp [decodeStepsBodyAt?]
  | s :: rest, pre, suf, hall => by
    have hfold_acc : ∀ (xs : List ProofStep) (init : ByteArray),
        xs.foldl (fun acc x => acc ++ encodeStep x) init =
          init ++ xs.foldl (fun acc x => acc ++ encodeStep x) ByteArray.empty := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, ByteArray.empty_append]
        rw [ih (init ++ encodeStep x), ih (encodeStep x), ByteArray.append_assoc]
    dsimp only [List.foldl_cons, List.length_cons]
    rw [ByteArray.empty_append]
    have hstep_fold : List.foldl (fun acc s => acc ++ encodeStep s) (encodeStep s) rest =
        encodeStep s ++ rest.foldl (fun acc x => acc ++ encodeStep x) ByteArray.empty :=
      hfold_acc rest (encodeStep s)
    rw [hstep_fold]
    let tail := rest.foldl (fun acc x => acc ++ encodeStep x) ByteArray.empty
    have hs_dec := decodeStepAt_encodeStep_append pre (tail ++ suf) s (hall s (List.Mem.head _))
    have hrew : pre ++ (encodeStep s ++ tail) ++ suf = pre ++ encodeStep s ++ (tail ++ suf) := by
      simp [ByteArray.append_assoc]
    have hrew2 : pre ++ (encodeStep s ++ tail) ++ suf = (pre ++ encodeStep s) ++ tail ++ suf := by
      simp [ByteArray.append_assoc]
    unfold decodeStepsBodyAt?
    rw [hrew, hs_dec]
    have ih := decodeStepsBodyAt_encode_append rest (pre ++ encodeStep s) suf
      (fun x hx => hall x (List.Mem.tail _ hx))
    dsimp only at ih
    have hrew3 : pre ++ encodeStep s ++ (tail ++ suf) = pre ++ encodeStep s ++ tail ++ suf := by
      simp [ByteArray.append_assoc]
    rw [hrew3, show pre.size + (encodeStep s).size = (pre ++ encodeStep s).size by simp [ByteArray.size_append]]
    dsimp only
    rw [ih]
    simp [ByteArray.size_append, Nat.add_assoc]

private theorem decodeStepsAt_encodeSteps_append (pre suf : ByteArray) (steps : List ProofStep)
    (hcnt : steps.length ≤ 512) (hall : ∀ s ∈ steps, s.prefixBits.length ≤ 512) :
    decodeStepsAt? (pre ++ encodeSteps steps ++ suf) pre.size =
      some (steps, pre.size + (encodeSteps steps).size) := by
  have hfold_acc : ∀ (xs : List ProofStep) (init : ByteArray),
      xs.foldl (fun acc x => acc ++ encodeStep x) init =
        init ++ xs.foldl (fun acc x => acc ++ encodeStep x) ByteArray.empty := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, ByteArray.empty_append]
      rw [ih (init ++ encodeStep x), ih (encodeStep x), ByteArray.append_assoc]
  let body := steps.foldl (fun acc x => acc ++ encodeStep x) ByteArray.empty
  have henc_eq : encodeSteps steps = pushWord32 ByteArray.empty steps.length.toUInt32 ++ body := by
    unfold encodeSteps
    exact hfold_acc steps (pushWord32 (ByteArray.emptyWithCapacity 4) steps.length.toUInt32)
  have hpw_sz : (pushWord32 ByteArray.empty steps.length.toUInt32).size = 4 :=
    pushWord32_empty_size steps.length.toUInt32
  have henc_sz : (encodeSteps steps).size = 4 + body.size := by
    rw [henc_eq, ByteArray.size_append, hpw_sz]
  have hge4 : ¬ (pre.size + 4 > (pre ++ encodeSteps steps ++ suf).size) := by
    simp [ByteArray.size_append, henc_sz]; omega
  unfold decodeStepsAt?
  rw [ite_eq_right hge4]
  have hrew1 : pre ++ encodeSteps steps ++ suf =
      pre ++ pushWord32 ByteArray.empty steps.length.toUInt32 ++ (body ++ suf) := by
    rw [henc_eq]; simp [ByteArray.append_assoc]
  have hw32 : word32At (pre ++ encodeSteps steps ++ suf) pre.size = steps.length.toUInt32 := by
    rw [hrew1]; exact word32At_pushWord32_append pre (body ++ suf) steps.length.toUInt32
  have htoNat : steps.length.toUInt32.toNat = steps.length := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : steps.length < 2 ^ 32)]
  rw [hw32, htoNat, ite_eq_right (by omega : ¬ (steps.length > 512))]
  have hrew2 : pre ++ encodeSteps steps ++ suf =
      (pre ++ pushWord32 ByteArray.empty steps.length.toUInt32) ++ body ++ suf := by
    rw [henc_eq]; simp [ByteArray.append_assoc]
  have hpre_sz : (pre ++ pushWord32 ByteArray.empty steps.length.toUInt32).size = pre.size + 4 := by
    rw [ByteArray.size_append, hpw_sz]
  rw [hrew2, ← hpre_sz, decodeStepsBodyAt_encode_append steps _ suf hall]
  exact congrArg some (Prod.ext rfl (by
    dsimp only
    rw [hpre_sz, henc_sz, show (List.foldl (fun acc s => acc ++ encodeStep s) ByteArray.empty steps) = body from rfl]; omega))

/-- Predicate that every branch prefix inside a node has length `≤ 512`. -/
def validNodePrefixes : Node → Prop
  | .empty => True
  | .leaf _ _ => True
  | .branch p l r => p.length ≤ 512 ∧ validNodePrefixes l ∧ validNodePrefixes r

private theorem decodeNodeAt_encodeNode_append :
    ∀ (n : Node) (fuel : Nat) (pre suf : ByteArray),
      nodeDepth n < fuel →
      validNodePrefixes n →
      decodeNodeAt? fuel (pre ++ encodeNode n ++ suf) pre.size =
        some (n, pre.size + (encodeNode n).size)
  | .empty, fuel, pre, suf, hfuel, _ => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h0sz : (ByteArray.mk #[0x00]).size = 1 := rfl
      have hsz : (encodeNode .empty).size = 1 := rfl
      have hlt : pre.size < (pre ++ encodeNode .empty ++ suf).size := by
        rw [ByteArray.size_append, ByteArray.size_append, hsz]; omega
      have hb : (pre ++ encodeNode .empty ++ suf)[pre.size]'hlt = 0x00 := by
        have h1 := ba_byte_at_append pre (ByteArray.mk #[0x00]) suf 0 (by decide)
        change byteOrZero (pre ++ encodeNode .empty ++ suf) (pre.size + 0) = 0x00 at h1
        rw [Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
        exact h1
      unfold decodeNodeAt?
      rw [dite_eq_left hlt, hb, hsz]
      rfl
  | .leaf k v, fuel, pre, suf, hfuel, _ => by
    cases fuel with
    | zero => omega
    | succ f =>
      have h1sz : (ByteArray.mk #[0x01]).size = 1 := rfl
      have hksz : k.toBytes.size = 64 := Digest64.toBytes_size k
      have hvsz : v.toBytes.size = 64 := Digest64.toBytes_size v
      have hsz : (encodeNode (.leaf k v)).size = 129 := by
        unfold encodeNode
        rw [ByteArray.size_append, ByteArray.size_append, h1sz, hksz, hvsz]
      have hlt : pre.size < (pre ++ encodeNode (.leaf k v) ++ suf).size := by
        rw [ByteArray.size_append, ByteArray.size_append, hsz]; omega
      have hb : (pre ++ encodeNode (.leaf k v) ++ suf)[pre.size]'hlt = 0x01 := by
        have h1 := ba_byte_at_append pre (ByteArray.mk #[0x01]) (k.toBytes ++ v.toBytes ++ suf) 0 (by decide)
        have heq : pre ++ ByteArray.mk #[0x01] ++ (k.toBytes ++ v.toBytes ++ suf) =
            pre ++ encodeNode (.leaf k v) ++ suf := by
          simp [encodeNode, ByteArray.append_assoc]
        rw [heq, Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
        exact h1
      have hk_dec : Digest64.ofBytesAt? (pre ++ encodeNode (.leaf k v) ++ suf) (pre.size + 1) = some k := by
        have hp : (pre ++ ByteArray.mk #[0x01]).size = pre.size + 1 := by
          rw [ByteArray.size_append, h1sz]
        rw [← hp, show pre ++ encodeNode (.leaf k v) ++ suf =
            (pre ++ ByteArray.mk #[0x01]) ++ k.toBytes ++ (v.toBytes ++ suf) by
          simp [encodeNode, ByteArray.append_assoc]]
        exact word64At_digest_append _ _ k
      have hv_dec : Digest64.ofBytesAt? (pre ++ encodeNode (.leaf k v) ++ suf) (pre.size + 65) = some v := by
        have hp : (pre ++ ByteArray.mk #[0x01] ++ k.toBytes).size = pre.size + 65 := by
          rw [ByteArray.size_append, ByteArray.size_append, h1sz, hksz]
        rw [← hp, show pre ++ encodeNode (.leaf k v) ++ suf =
            (pre ++ ByteArray.mk #[0x01] ++ k.toBytes) ++ v.toBytes ++ suf by
          simp [encodeNode, ByteArray.append_assoc]]
        exact word64At_digest_append _ _ v
      unfold decodeNodeAt?
      rw [dite_eq_left hlt, hb]
      simp only [show (0x01 : UInt8) ≠ 0x00 by decide, ↓reduceIte, hk_dec, hv_dec, hsz]
  | .branch p l r, fuel, pre, suf, hfuel, hpre => by
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨hp_le, hpl, hpr⟩ := hpre
      simp only [nodeDepth] at hfuel
      have h2sz : (ByteArray.mk #[0x02]).size = 1 := rfl
      have henc : encodeNode (.branch p l r) =
          ByteArray.mk #[0x02] ++ encodeBits p ++ encodeNode l ++ encodeNode r := rfl
      have hlt : pre.size < (pre ++ encodeNode (.branch p l r) ++ suf).size := by
        rw [henc]
        simp only [ByteArray.size_append, h2sz]
        omega
      have hb : (pre ++ encodeNode (.branch p l r) ++ suf)[pre.size]'hlt = 0x02 := by
        have h1 := ba_byte_at_append pre (ByteArray.mk #[0x02])
          (encodeBits p ++ encodeNode l ++ encodeNode r ++ suf) 0 (by decide)
        have heq : pre ++ ByteArray.mk #[0x02] ++
            (encodeBits p ++ encodeNode l ++ encodeNode r ++ suf) =
            pre ++ encodeNode (.branch p l r) ++ suf := by
          rw [henc]; simp [ByteArray.append_assoc]
        rw [heq, Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
        exact h1
      have hp_dec : decodeBitsAt? (pre ++ encodeNode (.branch p l r) ++ suf) (pre.size + 1) =
          some (p, pre.size + 1 + (encodeBits p).size) := by
        have hsz1 : (pre ++ ByteArray.mk #[0x02]).size = pre.size + 1 := by
          rw [ByteArray.size_append, h2sz]
        rw [← hsz1, show pre ++ encodeNode (.branch p l r) ++ suf =
            (pre ++ ByteArray.mk #[0x02]) ++ encodeBits p ++ (encodeNode l ++ encodeNode r ++ suf) by
          rw [henc]; simp [ByteArray.append_assoc]]
        exact decodeBitsAt_encodeBits_append _ _ p hp_le
      have hl_dec := decodeNodeAt_encodeNode_append l f
        (pre ++ ByteArray.mk #[0x02] ++ encodeBits p) (encodeNode r ++ suf) (by omega) hpl
      have hsz2 : (pre ++ ByteArray.mk #[0x02] ++ encodeBits p).size =
          pre.size + 1 + (encodeBits p).size := by
        simp only [ByteArray.size_append, h2sz]
      rw [hsz2] at hl_dec
      have hr_dec := decodeNodeAt_encodeNode_append r f
        (pre ++ ByteArray.mk #[0x02] ++ encodeBits p ++ encodeNode l) suf (by omega) hpr
      have hsz3 : (pre ++ ByteArray.mk #[0x02] ++ encodeBits p ++ encodeNode l).size =
          pre.size + 1 + (encodeBits p).size + (encodeNode l).size := by
        simp only [ByteArray.size_append, h2sz]
      rw [hsz3] at hr_dec
      have hrew_l : (pre ++ ByteArray.mk #[0x02] ++ encodeBits p) ++ encodeNode l ++ (encodeNode r ++ suf) =
          pre ++ encodeNode (.branch p l r) ++ suf := by
        rw [henc]; simp [ByteArray.append_assoc]
      have hrew_r : (pre ++ ByteArray.mk #[0x02] ++ encodeBits p ++ encodeNode l) ++ encodeNode r ++ suf =
          pre ++ encodeNode (.branch p l r) ++ suf := by
        rw [henc]; simp [ByteArray.append_assoc]
      rw [hrew_l] at hl_dec
      rw [hrew_r] at hr_dec
      unfold decodeNodeAt?
      rw [dite_eq_left hlt, hb]
      simp only [show (0x02 : UInt8) ≠ 0x00 by decide, show (0x02 : UInt8) ≠ 0x01 by decide,
        ↓reduceIte, hp_dec, hl_dec, hr_dec, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [henc]; simp only [ByteArray.size_append, h2sz]; omega

private theorem peekHeader_f8_append (tag : ObjectTag) (b1 : UInt8) (rest : ByteArray)
    (htag : tag.wireBytes = [0xF8, b1])
    (hdec : decodeF8? b1 = some tag)
    (hno_ver : tag.carriesIxVersion = false)
    (hnot_test : tag.isTestOnly = false)
    (hsec : tag.securityLevel? = none) :
    Ix.TagRegistry.peekHeader (Ix.TagRegistry.encodeHeader tag ++ rest) =
      .ok ⟨tag, none, 2, none⟩ := by
  have hhdr : (Ix.TagRegistry.encodeHeader tag).data.toList = [0xF8, b1] := by
    simp [Ix.TagRegistry.encodeHeader, hno_ver, ObjectTag.toByteArray, htag]
  have hlist : (Ix.TagRegistry.encodeHeader tag ++ rest).data.toList =
      [0xF8, b1] ++ rest.data.toList := by
    rw [ByteArray.data_append, Array.toList_append, hhdr]
  have hsz : 2 ≤ (Ix.TagRegistry.encodeHeader tag ++ rest).size := by
    rw [ByteArray.size, ← Array.length_toList, hlist]; simp
  have h0 : (Ix.TagRegistry.encodeHeader tag ++ rest)[0]'(by omega) = 0xF8 := by
    have hopt : (Ix.TagRegistry.encodeHeader tag ++ rest).data.toList[0]? = some 0xF8 := by
      rw [hlist]; rfl
    have hlt0 : 0 < (Ix.TagRegistry.encodeHeader tag ++ rest).data.toList.length := by
      rw [hlist]; simp
    rw [List.getElem?_eq_getElem hlt0, Option.some.injEq] at hopt
    exact hopt
  have h1 : (Ix.TagRegistry.encodeHeader tag ++ rest)[1]'(by omega) = b1 := by
    have hopt : (Ix.TagRegistry.encodeHeader tag ++ rest).data.toList[1]? = some b1 := by
      rw [hlist]; rfl
    have hlt1 : 1 < (Ix.TagRegistry.encodeHeader tag ++ rest).data.toList.length := by
      rw [hlist]; simp
    rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hopt
    exact hopt
  unfold Ix.TagRegistry.peekHeader
  rw [dite_eq_left (by omega : 0 < (Ix.TagRegistry.encodeHeader tag ++ rest).size)]
  dsimp only
  rw [h0]
  have h1_lt : 1 < (Ix.TagRegistry.encodeHeader tag ++ rest).size := by omega
  simp only [show isFrozenCoreNibble 0xF8 = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (decide (0xE0 ≤ (0xF8 : UInt8)) && decide ((0xF8 : UInt8) ≤ 0xE7)) = false by decide,
    show (decide (0xF0 ≤ (0xF8 : UInt8)) && decide ((0xF8 : UInt8) ≤ 0xF7)) = false by decide,
    show (((0xF8 : UInt8) == 0xE8) || ((0xF8 : UInt8) == 0xE9) || ((0xF8 : UInt8) == 0xEA) ||
      ((0xF8 : UInt8) == 0xEB) || ((0xF8 : UInt8) == 0xF8) || ((0xF8 : UInt8) == 0xF9) ||
      ((0xF8 : UInt8) == 0xFA) || ((0xF8 : UInt8) == 0xFB)) = true by decide,
    dite_eq_left h1_lt, h1]
  simp [hdec, hnot_test, hno_ver, hsec]

private theorem decodeNonInclusionWitnessAt?_append (pre : ByteArray) (w : NonInclusionWitness)
    (hw : match w with | .divergedBranch rem _ _ => rem.length ≤ 512 | _ => True) :
    decodeNonInclusionWitnessAt? (pre ++ encodeNonInclusionWitness w ++ ByteArray.empty) pre.size =
      some (w, (pre ++ encodeNonInclusionWitness w ++ ByteArray.empty).size) := by
  cases w with
  | emptyTrie =>
    have h0sz : (ByteArray.mk #[0x00]).size = 1 := rfl
    have he : encodeNonInclusionWitness .emptyTrie = ByteArray.mk #[0x00] := rfl
    have hlt : pre.size < (pre ++ ByteArray.mk #[0x00] ++ ByteArray.empty).size := by
      simp only [ByteArray.size_append, h0sz, ByteArray.size_empty]; omega
    have hb : (pre ++ ByteArray.mk #[0x00] ++ ByteArray.empty)[pre.size]'hlt = 0x00 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x00]) ByteArray.empty 0 (by rw [h0sz]; omega)
      rw [Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    rw [he]
    unfold decodeNonInclusionWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [↓reduceIte, ByteArray.size_append, h0sz, ByteArray.size_empty, Nat.add_zero]
  | divergedBranch rem lh rh =>
    have h1sz : (ByteArray.mk #[0x01]).size = 1 := rfl
    have hlh : lh.toBytes.size = 64 := Digest64.toBytes_size lh
    have hrh : rh.toBytes.size = 64 := Digest64.toBytes_size rh
    have he : encodeNonInclusionWitness (.divergedBranch rem lh rh) =
        ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes ++ rh.toBytes := rfl
    have hlt : pre.size < (pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty).size := by
      rw [he]; simp only [ByteArray.size_append, h1sz, hlh, hrh, ByteArray.size_empty]; omega
    have hb : (pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty)[pre.size]'hlt = 0x01 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x01]) (encodeBits rem ++ lh.toBytes ++ rh.toBytes) 0 (by rw [h1sz]; omega)
      have hq : pre ++ ByteArray.mk #[0x01] ++ (encodeBits rem ++ lh.toBytes ++ rh.toBytes) =
          pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
        rw [he]; simp [ByteArray.append_assoc]
      rw [hq, Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    have hrem_dec := decodeBitsAt_encodeBits_append (pre ++ ByteArray.mk #[0x01]) (lh.toBytes ++ rh.toBytes) rem hw
    have hlh_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem) rh.toBytes lh
    have hrh_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes) ByteArray.empty rh
    have hq1 : (pre ++ ByteArray.mk #[0x01]) ++ encodeBits rem ++ (lh.toBytes ++ rh.toBytes) =
        pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq2 : (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem) ++ lh.toBytes ++ rh.toBytes =
        pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq3 : (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes) ++ rh.toBytes ++ ByteArray.empty =
        pre ++ encodeNonInclusionWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    rw [hq1] at hrem_dec; rw [hq2] at hlh_dec; rw [hq3] at hrh_dec
    simp only [ByteArray.size_append, h1sz, hlh] at hrem_dec hlh_dec hrh_dec
    unfold decodeNonInclusionWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [show (0x01 : UInt8) ≠ 0x00 by decide, ↓reduceIte, hrem_dec, hlh_dec, hrh_dec,
      Option.some.injEq, Prod.mk.injEq, true_and]
    rw [he]; simp only [ByteArray.size_append, h1sz, hlh, hrh, ByteArray.size_empty]; omega
  | differentLeaf ek ev =>
    have h2sz : (ByteArray.mk #[0x02]).size = 1 := rfl
    have hek : ek.toBytes.size = 64 := Digest64.toBytes_size ek
    have hev : ev.toBytes.size = 64 := Digest64.toBytes_size ev
    have he : encodeNonInclusionWitness (.differentLeaf ek ev) =
        ByteArray.mk #[0x02] ++ ek.toBytes ++ ev.toBytes := rfl
    have hlt : pre.size < (pre ++ encodeNonInclusionWitness (.differentLeaf ek ev) ++ ByteArray.empty).size := by
      rw [he]; simp only [ByteArray.size_append, h2sz, hek, hev, ByteArray.size_empty]; omega
    have hb : (pre ++ encodeNonInclusionWitness (.differentLeaf ek ev) ++ ByteArray.empty)[pre.size]'hlt = 0x02 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x02]) (ek.toBytes ++ ev.toBytes) 0 (by rw [h2sz]; omega)
      have hq : pre ++ ByteArray.mk #[0x02] ++ (ek.toBytes ++ ev.toBytes) =
          pre ++ encodeNonInclusionWitness (.differentLeaf ek ev) ++ ByteArray.empty := by
        rw [he]; simp [ByteArray.append_assoc]
      rw [hq, Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    have hek_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x02]) ev.toBytes ek
    have hev_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x02] ++ ek.toBytes) ByteArray.empty ev
    have hq1 : (pre ++ ByteArray.mk #[0x02]) ++ ek.toBytes ++ ev.toBytes =
        pre ++ encodeNonInclusionWitness (.differentLeaf ek ev) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq2 : (pre ++ ByteArray.mk #[0x02] ++ ek.toBytes) ++ ev.toBytes ++ ByteArray.empty =
        pre ++ encodeNonInclusionWitness (.differentLeaf ek ev) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    rw [hq1] at hek_dec; rw [hq2] at hev_dec
    simp only [ByteArray.size_append, h2sz, hek] at hek_dec hev_dec
    unfold decodeNonInclusionWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [show (0x02 : UInt8) ≠ 0x00 by decide, show (0x02 : UInt8) ≠ 0x01 by decide,
      ↓reduceIte, hek_dec, hev_dec, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [he]; simp only [ByteArray.size_append, h2sz, hek, hev, ByteArray.size_empty]

private theorem decodePrefixListingWitnessAt?_append (pre : ByteArray) (w : PrefixListingWitness)
    (hw : match w with
          | .divergedBranch rem _ _ => rem.length ≤ 512
          | .matchingSubtree n => nodeDepth n < 513 ∧ validNodePrefixes n
          | _ => True) :
    decodePrefixListingWitnessAt? (pre ++ encodePrefixListingWitness w ++ ByteArray.empty) pre.size =
      some (w, (pre ++ encodePrefixListingWitness w ++ ByteArray.empty).size) := by
  cases w with
  | emptyTrie =>
    have h0sz : (ByteArray.mk #[0x00]).size = 1 := rfl
    have he : encodePrefixListingWitness .emptyTrie = ByteArray.mk #[0x00] := rfl
    have hlt : pre.size < (pre ++ ByteArray.mk #[0x00] ++ ByteArray.empty).size := by
      simp only [ByteArray.size_append, h0sz, ByteArray.size_empty]; omega
    have hb : (pre ++ ByteArray.mk #[0x00] ++ ByteArray.empty)[pre.size]'hlt = 0x00 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x00]) ByteArray.empty 0 (by rw [h0sz]; omega)
      rw [Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    rw [he]
    unfold decodePrefixListingWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [↓reduceIte, ByteArray.size_append, h0sz, ByteArray.size_empty, Nat.add_zero]
  | divergedBranch rem lh rh =>
    have h1sz : (ByteArray.mk #[0x01]).size = 1 := rfl
    have hlh : lh.toBytes.size = 64 := Digest64.toBytes_size lh
    have hrh : rh.toBytes.size = 64 := Digest64.toBytes_size rh
    have he : encodePrefixListingWitness (.divergedBranch rem lh rh) =
        ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes ++ rh.toBytes := rfl
    have hlt : pre.size < (pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty).size := by
      rw [he]; simp only [ByteArray.size_append, h1sz, hlh, hrh, ByteArray.size_empty]; omega
    have hb : (pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty)[pre.size]'hlt = 0x01 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x01]) (encodeBits rem ++ lh.toBytes ++ rh.toBytes) 0 (by rw [h1sz]; omega)
      have hq' : pre ++ ByteArray.mk #[0x01] ++ (encodeBits rem ++ lh.toBytes ++ rh.toBytes) =
          pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
        rw [he]; simp [ByteArray.append_assoc]
      rw [hq', Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    have hrem_dec := decodeBitsAt_encodeBits_append (pre ++ ByteArray.mk #[0x01]) (lh.toBytes ++ rh.toBytes) rem hw
    have hlh_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem) rh.toBytes lh
    have hrh_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes) ByteArray.empty rh
    have hq1 : (pre ++ ByteArray.mk #[0x01]) ++ encodeBits rem ++ (lh.toBytes ++ rh.toBytes) =
        pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq2 : (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem) ++ lh.toBytes ++ rh.toBytes =
        pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq3 : (pre ++ ByteArray.mk #[0x01] ++ encodeBits rem ++ lh.toBytes) ++ rh.toBytes ++ ByteArray.empty =
        pre ++ encodePrefixListingWitness (.divergedBranch rem lh rh) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    rw [hq1] at hrem_dec; rw [hq2] at hlh_dec; rw [hq3] at hrh_dec
    simp only [ByteArray.size_append, h1sz, hlh] at hrem_dec hlh_dec hrh_dec
    unfold decodePrefixListingWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [show (0x01 : UInt8) ≠ 0x00 by decide, ↓reduceIte, hrem_dec, hlh_dec, hrh_dec,
      Option.some.injEq, Prod.mk.injEq, true_and]
    rw [he]; simp only [ByteArray.size_append, h1sz, hlh, hrh, ByteArray.size_empty]; omega
  | nonMatchingLeaf k v =>
    have h2sz : (ByteArray.mk #[0x02]).size = 1 := rfl
    have hk : k.toBytes.size = 64 := Digest64.toBytes_size k
    have hv : v.toBytes.size = 64 := Digest64.toBytes_size v
    have he : encodePrefixListingWitness (.nonMatchingLeaf k v) =
        ByteArray.mk #[0x02] ++ k.toBytes ++ v.toBytes := rfl
    have hlt : pre.size < (pre ++ encodePrefixListingWitness (.nonMatchingLeaf k v) ++ ByteArray.empty).size := by
      rw [he]; simp only [ByteArray.size_append, h2sz, hk, hv, ByteArray.size_empty]; omega
    have hb : (pre ++ encodePrefixListingWitness (.nonMatchingLeaf k v) ++ ByteArray.empty)[pre.size]'hlt = 0x02 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x02]) (k.toBytes ++ v.toBytes) 0 (by rw [h2sz]; omega)
      have hq' : pre ++ ByteArray.mk #[0x02] ++ (k.toBytes ++ v.toBytes) =
          pre ++ encodePrefixListingWitness (.nonMatchingLeaf k v) ++ ByteArray.empty := by
        rw [he]; simp [ByteArray.append_assoc]
      rw [hq', Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    have hk_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x02]) v.toBytes k
    have hv_dec := word64At_digest_append (pre ++ ByteArray.mk #[0x02] ++ k.toBytes) ByteArray.empty v
    have hq1 : (pre ++ ByteArray.mk #[0x02]) ++ k.toBytes ++ v.toBytes =
        pre ++ encodePrefixListingWitness (.nonMatchingLeaf k v) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    have hq2 : (pre ++ ByteArray.mk #[0x02] ++ k.toBytes) ++ v.toBytes ++ ByteArray.empty =
        pre ++ encodePrefixListingWitness (.nonMatchingLeaf k v) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    rw [hq1] at hk_dec; rw [hq2] at hv_dec
    simp only [ByteArray.size_append, h2sz, hk] at hk_dec hv_dec
    unfold decodePrefixListingWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [show (0x02 : UInt8) ≠ 0x00 by decide, show (0x02 : UInt8) ≠ 0x01 by decide,
      ↓reduceIte, hk_dec, hv_dec, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [he]; simp only [ByteArray.size_append, h2sz, hk, hv, ByteArray.size_empty]
  | matchingSubtree n =>
    obtain ⟨hdepth, hnp⟩ := hw
    have h3sz : (ByteArray.mk #[0x03]).size = 1 := rfl
    have he : encodePrefixListingWitness (.matchingSubtree n) =
        ByteArray.mk #[0x03] ++ encodeNode n := rfl
    have hlt : pre.size < (pre ++ encodePrefixListingWitness (.matchingSubtree n) ++ ByteArray.empty).size := by
      rw [he]; simp only [ByteArray.size_append, h3sz, ByteArray.size_empty]; omega
    have hb : (pre ++ encodePrefixListingWitness (.matchingSubtree n) ++ ByteArray.empty)[pre.size]'hlt = 0x03 := by
      have h1 := ba_byte_at_append pre (ByteArray.mk #[0x03]) (encodeNode n) 0 (by rw [h3sz]; omega)
      have hq' : pre ++ ByteArray.mk #[0x03] ++ encodeNode n =
          pre ++ encodePrefixListingWitness (.matchingSubtree n) ++ ByteArray.empty := by
        rw [he]; simp [ByteArray.append_assoc]
      rw [hq', Nat.add_zero, byteOrZero, dite_eq_left hlt] at h1
      exact h1
    have hn_dec := decodeNodeAt_encodeNode_append n 513 (pre ++ ByteArray.mk #[0x03]) ByteArray.empty hdepth hnp
    have hq1 : (pre ++ ByteArray.mk #[0x03]) ++ encodeNode n ++ ByteArray.empty =
        pre ++ encodePrefixListingWitness (.matchingSubtree n) ++ ByteArray.empty := by
      rw [he]; simp [ByteArray.append_assoc]
    rw [hq1] at hn_dec
    simp only [ByteArray.size_append, h3sz] at hn_dec
    unfold decodePrefixListingWitnessAt?
    rw [dite_eq_left hlt, hb]
    simp only [show (0x03 : UInt8) ≠ 0x00 by decide, show (0x03 : UInt8) ≠ 0x01 by decide,
      show (0x03 : UInt8) ≠ 0x02 by decide, ↓reduceIte, hn_dec,
      Option.some.injEq, Prod.mk.injEq, true_and]
    rw [he]; simp only [ByteArray.size_append, h3sz, ByteArray.size_empty]; omega

/-- Wire codec round-trip for `F8 40` (`InclusionProof`). -/
theorem decodeInclusionProof_encodeInclusionProof (p : InclusionProof)
    (hcnt : p.steps.length ≤ 512) (hsteps : ∀ s ∈ p.steps, s.prefixBits.length ≤ 512) :
    decodeInclusionProof? (encodeInclusionProof p) = some p := by
  have hhdr_sz : inclusionHeader.size = 2 := by decide
  have hksz : p.key.toBytes.size = 64 := Digest64.toBytes_size p.key
  have hvsz : p.value.toBytes.size = 64 := Digest64.toBytes_size p.value
  have hpk : Ix.TagRegistry.peekHeader
      (inclusionHeader ++ (p.key.toBytes ++ p.value.toBytes ++ encodeSteps p.steps)) =
      .ok ⟨.hcbptInclusionProof, none, 2, none⟩ :=
    peekHeader_f8_append .hcbptInclusionProof 0x40
      (p.key.toBytes ++ p.value.toBytes ++ encodeSteps p.steps) rfl rfl rfl rfl rfl
  have heq : encodeInclusionProof p =
      inclusionHeader ++ (p.key.toBytes ++ p.value.toBytes ++ encodeSteps p.steps) := by
    unfold encodeInclusionProof; simp [ByteArray.append_assoc]
  have hk_dec : Digest64.ofBytesAt? (encodeInclusionProof p) 2 = some p.key := by
    rw [← hhdr_sz, show encodeInclusionProof p =
        inclusionHeader ++ p.key.toBytes ++ (p.value.toBytes ++ encodeSteps p.steps) by
      unfold encodeInclusionProof; simp [ByteArray.append_assoc]]
    exact word64At_digest_append _ _ p.key
  have hv_dec : Digest64.ofBytesAt? (encodeInclusionProof p) 66 = some p.value := by
    have hp : (inclusionHeader ++ p.key.toBytes).size = 66 := by
      simp [ByteArray.size_append, hhdr_sz, hksz]
    rw [← hp, show encodeInclusionProof p =
        (inclusionHeader ++ p.key.toBytes) ++ p.value.toBytes ++ encodeSteps p.steps by
      unfold encodeInclusionProof; simp [ByteArray.append_assoc]]
    exact word64At_digest_append _ _ p.value
  have hs_dec : decodeStepsAt? (encodeInclusionProof p) 130 =
      some (p.steps, (encodeInclusionProof p).size) := by
    have hp : (inclusionHeader ++ p.key.toBytes ++ p.value.toBytes).size = 130 := by
      simp [ByteArray.size_append, hhdr_sz, hksz, hvsz]
    rw [← hp, show encodeInclusionProof p =
        (inclusionHeader ++ p.key.toBytes ++ p.value.toBytes) ++ encodeSteps p.steps ++ ByteArray.empty by
      unfold encodeInclusionProof; simp [ByteArray.append_assoc]]
    simpa [ByteArray.size_append, hp] using
      decodeStepsAt_encodeSteps_append (inclusionHeader ++ p.key.toBytes ++ p.value.toBytes)
        ByteArray.empty p.steps hcnt hsteps
  unfold decodeInclusionProof?
  rw [heq, hpk, ← heq, hk_dec, hv_dec, hs_dec]
  have htag_beq : (ObjectTag.hcbptInclusionProof == ObjectTag.hcbptInclusionProof) = true := rfl
  simp [htag_beq]

/-- Wire codec round-trip for `F8 41` (`NonInclusionProof`). -/
theorem decodeNonInclusionProof_encodeNonInclusionProof (p : NonInclusionProof)
    (hcnt : p.steps.length ≤ 512)
    (hsteps : ∀ s ∈ p.steps, s.prefixBits.length ≤ 512)
    (hw : match p.witness with
          | .divergedBranch rem _ _ => rem.length ≤ 512
          | _ => True) :
    decodeNonInclusionProof? (encodeNonInclusionProof p) = some p := by
  have hhdr_sz : nonInclusionHeader.size = 2 := by decide
  have hksz : p.key.toBytes.size = 64 := Digest64.toBytes_size p.key
  have hpk : Ix.TagRegistry.peekHeader
      (nonInclusionHeader ++ (p.key.toBytes ++ encodeSteps p.steps ++ encodeNonInclusionWitness p.witness)) =
      .ok ⟨.hcbptNonInclusionProof, none, 2, none⟩ :=
    peekHeader_f8_append .hcbptNonInclusionProof 0x41
      (p.key.toBytes ++ encodeSteps p.steps ++ encodeNonInclusionWitness p.witness) rfl rfl rfl rfl rfl
  have heq : encodeNonInclusionProof p =
      nonInclusionHeader ++ (p.key.toBytes ++ encodeSteps p.steps ++ encodeNonInclusionWitness p.witness) := by
    unfold encodeNonInclusionProof; simp [ByteArray.append_assoc]
  have hk_dec : Digest64.ofBytesAt? (encodeNonInclusionProof p) 2 = some p.key := by
    rw [← hhdr_sz, show encodeNonInclusionProof p =
        nonInclusionHeader ++ p.key.toBytes ++ (encodeSteps p.steps ++ encodeNonInclusionWitness p.witness) by
      unfold encodeNonInclusionProof; simp [ByteArray.append_assoc]]
    exact word64At_digest_append _ _ p.key
  let pre := nonInclusionHeader ++ p.key.toBytes ++ encodeSteps p.steps
  have hpre1 : (nonInclusionHeader ++ p.key.toBytes).size = 66 := by
    simp [ByteArray.size_append, hhdr_sz, hksz]
  have hs_dec : decodeStepsAt? (encodeNonInclusionProof p) 66 = some (p.steps, pre.size) := by
    rw [← hpre1, show encodeNonInclusionProof p =
        (nonInclusionHeader ++ p.key.toBytes) ++ encodeSteps p.steps ++ encodeNonInclusionWitness p.witness by
      unfold encodeNonInclusionProof; simp [ByteArray.append_assoc]]
    simpa [pre, ByteArray.size_append] using
      decodeStepsAt_encodeSteps_append (nonInclusionHeader ++ p.key.toBytes)
        (encodeNonInclusionWitness p.witness) p.steps hcnt hsteps
  have hw_dec : decodeNonInclusionWitnessAt? (encodeNonInclusionProof p) pre.size =
      some (p.witness, (encodeNonInclusionProof p).size) := by
    have hrew : encodeNonInclusionProof p = pre ++ encodeNonInclusionWitness p.witness ++ ByteArray.empty := by
      simp [encodeNonInclusionProof, pre]
    rw [hrew]
    exact decodeNonInclusionWitnessAt?_append pre p.witness hw
  unfold decodeNonInclusionProof?
  rw [heq, hpk, ← heq, hk_dec, hs_dec]
  dsimp only
  rw [hw_dec]
  have htag_beq : (ObjectTag.hcbptNonInclusionProof == ObjectTag.hcbptNonInclusionProof) = true := rfl
  simp [htag_beq]

/-- Wire codec round-trip for `F8 42` (`PrefixListingProof`). -/
theorem decodePrefixListingProof_encodePrefixListingProof (p : PrefixListingProof)
    (hq : p.queryPrefix.length ≤ 512)
    (hcnt : p.steps.length ≤ 512)
    (hsteps : ∀ s ∈ p.steps, s.prefixBits.length ≤ 512)
    (hw : match p.witness with
          | .divergedBranch rem _ _ => rem.length ≤ 512
          | .matchingSubtree n => nodeDepth n < 513 ∧ validNodePrefixes n
          | _ => True) :
    decodePrefixListingProof? (encodePrefixListingProof p) = some p := by
  have hhdr_sz : prefixListingHeader.size = 2 := by decide
  have hpk : Ix.TagRegistry.peekHeader
      (prefixListingHeader ++ (encodeBits p.queryPrefix ++ encodeSteps p.steps ++
        encodePrefixListingWitness p.witness)) =
      .ok ⟨.hcbptPrefixListingProof, none, 2, none⟩ :=
    peekHeader_f8_append .hcbptPrefixListingProof 0x42
      (encodeBits p.queryPrefix ++ encodeSteps p.steps ++ encodePrefixListingWitness p.witness)
      rfl rfl rfl rfl rfl
  have heq : encodePrefixListingProof p =
      prefixListingHeader ++ (encodeBits p.queryPrefix ++ encodeSteps p.steps ++
        encodePrefixListingWitness p.witness) := by
    unfold encodePrefixListingProof; simp [ByteArray.append_assoc]
  let pre1 := prefixListingHeader ++ encodeBits p.queryPrefix
  let pre2 := pre1 ++ encodeSteps p.steps
  have hq_dec : decodeBitsAt? (encodePrefixListingProof p) 2 = some (p.queryPrefix, pre1.size) := by
    rw [← hhdr_sz, show encodePrefixListingProof p =
        prefixListingHeader ++ encodeBits p.queryPrefix ++
          (encodeSteps p.steps ++ encodePrefixListingWitness p.witness) by
      unfold encodePrefixListingProof; simp [ByteArray.append_assoc]]
    simpa [pre1, ByteArray.size_append] using
      decodeBitsAt_encodeBits_append prefixListingHeader
        (encodeSteps p.steps ++ encodePrefixListingWitness p.witness) p.queryPrefix hq
  have hs_dec : decodeStepsAt? (encodePrefixListingProof p) pre1.size = some (p.steps, pre2.size) := by
    rw [show encodePrefixListingProof p =
        pre1 ++ encodeSteps p.steps ++ encodePrefixListingWitness p.witness by
      simp [encodePrefixListingProof, pre1, ByteArray.append_assoc]]
    simpa [pre2, ByteArray.size_append] using
      decodeStepsAt_encodeSteps_append pre1 (encodePrefixListingWitness p.witness) p.steps hcnt hsteps
  have hw_dec : decodePrefixListingWitnessAt? (encodePrefixListingProof p) pre2.size =
      some (p.witness, (encodePrefixListingProof p).size) := by
    have hrew : encodePrefixListingProof p =
        pre2 ++ encodePrefixListingWitness p.witness ++ ByteArray.empty := by
      simp [encodePrefixListingProof, pre2, pre1, ByteArray.append_assoc]
    rw [hrew]
    exact decodePrefixListingWitnessAt?_append pre2 p.witness hw
  unfold decodePrefixListingProof?
  rw [heq, hpk, ← heq, hq_dec]
  dsimp only
  rw [hs_dec]
  dsimp only
  rw [hw_dec]
  have htag_beq : (ObjectTag.hcbptPrefixListingProof == ObjectTag.hcbptPrefixListingProof) = true := rfl
  simp [htag_beq]

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Crypto.Hcbpt512.get_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_empty

/-- info: 'Ix.Crypto.Hcbpt512.insert_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms insert_wf

/-- info: 'Ix.Crypto.Hcbpt512.get_insert_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_insert_self

/-- info: 'Ix.Crypto.Hcbpt512.get_insert_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_insert_ne

/-- info: 'Ix.Crypto.Hcbpt512.verifyInclusion_proveInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verifyInclusion_proveInclusion

/-- info: 'Ix.Crypto.Hcbpt512.verifyNonInclusion_proveNonInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verifyNonInclusion_proveNonInclusion

/-- info: 'Ix.Crypto.Hcbpt512.verifyPrefixListing_provePrefixListing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verifyPrefixListing_provePrefixListing

/--
info: 'Ix.Crypto.Hcbpt512.decodeInclusionProof_encodeInclusionProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms decodeInclusionProof_encodeInclusionProof

/--
info: 'Ix.Crypto.Hcbpt512.decodeNonInclusionProof_encodeNonInclusionProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms decodeNonInclusionProof_encodeNonInclusionProof

/--
info: 'Ix.Crypto.Hcbpt512.decodePrefixListingProof_encodePrefixListingProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms decodePrefixListingProof_encodePrefixListingProof

end Ix.Crypto.Hcbpt512
