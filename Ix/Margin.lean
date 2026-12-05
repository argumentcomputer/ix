/-
  # Margin: Compact Merkle inclusion proofs for curated constant tables

  Implements amortized marginal inclusion proofs for curated export tables of
  up to 256 constants bound to a committed canonical Merkle root (or a shared
  transparent STARK `CheckEnv` proof over that root).

  ## Canonical compact binary wire format (path-only, up to 256 constants)

  ```text
  [index : UInt8] [sibling_0 : 32 B] ... [sibling_{d-1} : 32 B]
  ```

  - `index` is the 0-based position of the constant in the sorted, deduplicated
    canonical leaf order (`0 ≤ index < 2^d`, `0 ≤ d ≤ 8`). Bit `i` of `index`
    (`(index >>> i) &&& 1 == 1`) is `isLeft` at level `i`, matching
    `Ix.Merkle.merkleProofCanonical`. Unused high bits (`index ≥ 2^d`) are
    refused by the decoder so every proof has a unique canonical encoding.
  - Exact byte size is `1 + 32 * d`:
    - 1 constant (`d = 0`): 1 B
    - 128 constants (`d = 7`): 225 B
    - 256 constants (`d = 8`): **257 B** (`≤ 262 B`, fitting Fermat's margin note)

  ## Embedded-leaf option (up to 128 constants)

  When a reader holds only the theorem statement and not the full constant
  record needed to recompute its 32-byte Ixon address (or holds a hidden proof
  commitment), the 32-byte leaf/commitment can be embedded inside the margin:

  ```text
  [index : UInt8] [leaf : 32 B] [sibling_0 : 32 B] ... [sibling_{d-1} : 32 B]
  ```

  - Exact byte size is `33 + 32 * d` (`0 ≤ d ≤ 7`, `index < 2^d`):
    - 128 constants (`d = 7`): **257 B** (`≤ 262 B`, fitting Fermat's margin note).
-/
module
public import Ix.Address
public import Ix.Merkle
public import Ix.AssumptionTree
public import Lean.Data.Json

public section

namespace Ix.Margin

open Lean (Json)
open Ix.Merkle

/-- Maximum number of constants in a path-only margin table (depth ≤ 8, ≤ 257 B). -/
def maxLeaves : Nat := 256

/-- Maximum Merkle tree depth for a path-only margin proof (257 B ≤ 262 B). -/
def maxDepth : Nat := 8

/-- Maximum number of constants in an embedded-leaf margin table (depth ≤ 7, ≤ 257 B). -/
def maxEmbeddedLeaves : Nat := 128

/-- Maximum Merkle tree depth for an embedded-leaf margin proof (257 B ≤ 262 B). -/
def maxEmbeddedDepth : Nat := 7

/-- Fermat's margin note budget in bytes (262 bytes). -/
def fermatMarginBudget : Nat := 262

/-- Exact canonical Merkle tree depth for `n` deduplicated leaves (`n ≥ 1`). -/
def depthForCount (n : Nat) : Nat :=
  if n ≤ 1 then 0 else go n 0
where
  go (k acc : Nat) : Nat :=
    if h : k ≤ 1 then acc
    else go ((k + 1) / 2) (acc + 1)
  termination_by k
  decreasing_by omega

/-- A single entry in a curated margin export table. -/
structure MarginEntry where
  address : Address
  name : Option String := none
  deriving BEq, Repr, Inhabited

/-- A curated canonical export table of `1..256` constants, sorted strictly by
    `Address` and bound to its canonical Merkle root (and optionally an
    aggregate/CheckEnv proof digest). -/
structure MarginTable where
  version : Nat := 1
  root : Address
  entries : Array MarginEntry
  proof : Option Address := none
  deriving BEq, Repr, Inhabited

/-- Compact canonical Merkle inclusion proof (path-only):
    `1`-byte leaf index + `depth × 32`-byte sibling hashes (`depth ≤ 8`, ≤ 257 B). -/
structure MarginProof where
  index : UInt8
  siblings : Array Address
  deriving BEq, Repr, Inhabited

/-- Compact canonical Merkle inclusion proof with embedded 32-byte leaf/commitment:
    `1`-byte leaf index + `32`-byte leaf + `depth × 32`-byte sibling hashes
    (`depth ≤ 7`, ≤ 257 B, supporting up to 128 constants within 262 B). -/
structure MarginEmbeddedProof where
  index : UInt8
  leaf : Address
  siblings : Array Address
  deriving BEq, Repr, Inhabited

/-! ## Compact binary wire codecs -/

namespace MarginProof

/-- Canonical depth of this inclusion proof. -/
def depth (p : MarginProof) : Nat := p.siblings.size

/-- Exact serialized wire size in bytes (`1 + 32 * depth`). -/
def wireSize (p : MarginProof) : Nat := 1 + 32 * p.siblings.size

/-- Reconstruct the `Ix.Merkle.MerklePath` from `index` bits and `siblings`. -/
def toMerklePath (p : MarginProof) : MerklePath :=
  p.siblings.zipIdx.map fun (sib, level) =>
    (sib, ((p.index.toNat >>> level) &&& 1) == 1)

/-- Serialize to canonical compact binary wire format (`1 + 32 * depth` bytes).
    Fails closed if `depth > 8`, `index ≥ 2^depth`, or any sibling is not 32 bytes. -/
def ser (p : MarginProof) : Except String ByteArray := do
  if p.siblings.size > maxDepth then
    throw s!"margin proof depth {p.siblings.size} exceeds maximum {maxDepth}"
  if p.index.toNat ≥ 2 ^ p.siblings.size then
    throw s!"margin proof index {p.index.toNat} out of range for depth {p.siblings.size}"
  let mut out := ByteArray.emptyWithCapacity (1 + 32 * p.siblings.size)
  out := out.push p.index
  for (sib, i) in p.siblings.zipIdx do
    if sib.hash.size != 32 then
      throw s!"margin proof sibling {i} has {sib.hash.size} bytes, expected 32"
    out := out.append sib.hash
  return out

/-- Deserialize from canonical compact binary wire format. Fails closed on
    empty input, trailing/truncated bytes, `depth > 8`, or nonzero high index
    bits (`index ≥ 2^depth`). -/
def de (bytes : ByteArray) : Except String MarginProof := do
  if bytes.isEmpty then
    throw "margin proof is empty (expected at least 1 index byte)"
  let bodyLen := bytes.size - 1
  if bodyLen % 32 != 0 then
    throw s!"margin proof has invalid byte length {bytes.size} (expected 1 + 32*depth)"
  let depth := bodyLen / 32
  if depth > maxDepth then
    throw s!"margin proof depth {depth} exceeds maximum {maxDepth} ({bytes.size} bytes)"
  let index := bytes[0]!
  if index.toNat ≥ 2 ^ depth then
    throw s!"margin proof index {index.toNat} sets bits above depth {depth} (non-canonical)"
  let mut siblings : Array Address := Array.mkEmpty depth
  for i in [:depth] do
    let lo := 1 + 32 * i
    siblings := siblings.push ⟨bytes.extract lo (lo + 32)⟩
  return { index, siblings }

/-- Verify that `leaf` is included at `p.index` under `root`. Rejects proofs
    violating canonical depth/index bounds even before hashing. -/
def verify (root : Address) (leaf : Address) (p : MarginProof) : Bool :=
  if p.siblings.size > maxDepth || p.index.toNat ≥ 2 ^ p.siblings.size then
    false
  else
    verifyMerkleProof root leaf p.toMerklePath

end MarginProof

namespace MarginEmbeddedProof

/-- Canonical depth of this embedded-leaf inclusion proof. -/
def depth (p : MarginEmbeddedProof) : Nat := p.siblings.size

/-- Exact serialized wire size in bytes (`33 + 32 * depth`). -/
def wireSize (p : MarginEmbeddedProof) : Nat := 33 + 32 * p.siblings.size

/-- Reconstruct the `Ix.Merkle.MerklePath` from `index` bits and `siblings`. -/
def toMerklePath (p : MarginEmbeddedProof) : MerklePath :=
  p.siblings.zipIdx.map fun (sib, level) =>
    (sib, ((p.index.toNat >>> level) &&& 1) == 1)

/-- Serialize to canonical embedded-leaf binary wire format (`33 + 32 * depth` bytes).
    Fails closed if `depth > 7`, `index ≥ 2^depth`, or any address is not 32 bytes. -/
def ser (p : MarginEmbeddedProof) : Except String ByteArray := do
  if p.siblings.size > maxEmbeddedDepth then
    throw s!"embedded-leaf margin proof depth {p.siblings.size} exceeds maximum {maxEmbeddedDepth}"
  if p.index.toNat ≥ 2 ^ p.siblings.size then
    throw s!"embedded-leaf margin proof index {p.index.toNat} out of range for depth {p.siblings.size}"
  if p.leaf.hash.size != 32 then
    throw s!"embedded-leaf margin proof leaf has {p.leaf.hash.size} bytes, expected 32"
  let mut out := ByteArray.emptyWithCapacity (33 + 32 * p.siblings.size)
  out := out.push p.index
  out := out.append p.leaf.hash
  for (sib, i) in p.siblings.zipIdx do
    if sib.hash.size != 32 then
      throw s!"embedded-leaf margin proof sibling {i} has {sib.hash.size} bytes, expected 32"
    out := out.append sib.hash
  return out

/-- Deserialize from canonical embedded-leaf binary wire format. Fails closed on
    short input (`< 33` bytes), misaligned byte length, `depth > 7`, or
    nonzero high index bits (`index ≥ 2^depth`). -/
def de (bytes : ByteArray) : Except String MarginEmbeddedProof := do
  if bytes.size < 33 then
    throw s!"embedded-leaf margin proof too short ({bytes.size} bytes, expected at least 33)"
  let bodyLen := bytes.size - 33
  if bodyLen % 32 != 0 then
    throw s!"embedded-leaf margin proof has invalid byte length {bytes.size} (expected 33 + 32*depth)"
  let depth := bodyLen / 32
  if depth > maxEmbeddedDepth then
    throw s!"embedded-leaf margin proof depth {depth} exceeds maximum {maxEmbeddedDepth} ({bytes.size} bytes)"
  let index := bytes[0]!
  if index.toNat ≥ 2 ^ depth then
    throw s!"embedded-leaf margin proof index {index.toNat} sets bits above depth {depth} (non-canonical)"
  let leaf : Address := ⟨bytes.extract 1 33⟩
  let mut siblings : Array Address := Array.mkEmpty depth
  for i in [:depth] do
    let lo := 33 + 32 * i
    siblings := siblings.push ⟨bytes.extract lo (lo + 32)⟩
  return { index, leaf, siblings }

/-- Verify that the embedded `p.leaf` is included at `p.index` under `root`. -/
def verify (root : Address) (p : MarginEmbeddedProof) : Bool :=
  if p.siblings.size > maxEmbeddedDepth || p.index.toNat ≥ 2 ^ p.siblings.size then
    false
  else
    verifyMerkleProof root p.leaf p.toMerklePath

end MarginEmbeddedProof

/-! ## Curated export tables -/

namespace MarginTable

/-- Deterministic comparator: ascending by `Address`, breaking ties by `name`. -/
private def entryLt (a b : MarginEntry) : Bool :=
  match Address.cmpBytes a.address b.address with
  | .lt => true
  | .gt => false
  | .eq =>
    match a.name, b.name with
    | some x, some y => x < y
    | some _, none => true
    | none, _ => false

/-- Build a canonical curated export table from raw entries. Sorts by `Address`,
    deduplicates identical addresses, checks `1 ≤ count ≤ maxLeaves` (256), and
    computes the canonical Merkle root. -/
def build (entries : Array MarginEntry) (proof? : Option Address := none)
    (limit : Nat := maxLeaves) : Except String MarginTable := do
  if limit > maxLeaves then
    throw s!"margin table limit {limit} exceeds maximum {maxLeaves}"
  let sorted := entries.qsort entryLt
  if sorted.isEmpty then
    throw "margin table cannot be empty"
  let mut dedup : Array MarginEntry := #[sorted[0]!]
  for i in [1:sorted.size] do
    let cur := sorted[i]!
    let prev := dedup.back!
    if cur.address == prev.address then
      if prev.name.isNone && cur.name.isSome then
        dedup := dedup.set! (dedup.size - 1) cur
    else
      dedup := dedup.push cur
  if dedup.size > limit then
    throw s!"margin table has {dedup.size} distinct constants, exceeding limit {limit}"
  let leaves := dedup.map (·.address)
  let some root := merkleRootCanonical leaves
    | throw "failed to compute canonical merkle root for margin table"
  return { version := 1, root, entries := dedup, proof := proof? }

/-- Canonical depth of the table's Merkle tree. -/
def depth (t : MarginTable) : Nat := depthForCount t.entries.size

/-- Build the corresponding `Ix.AssumptionTree` whose root equals `t.root`. -/
def assumptionTree (t : MarginTable) : Except String Ix.AssumptionTree := do
  let leaves := t.entries.map (·.address)
  match Ix.AssumptionTree.canonical leaves with
  | some tree =>
    if tree.root != t.root then
      throw s!"assumption tree root {tree.root} does not match table root {t.root}"
    return tree
  | none => throw "margin table has no leaves for assumption tree"

/-- Resolve a target specified as either a 64-char hex address or a constant
    name present in `t.entries`. -/
def resolveTarget (t : MarginTable) (target : String) : Except String Address := do
  if let some addr := Address.fromString target then
    if t.entries.any (·.address == addr) then
      return addr
    throw s!"address {addr} is not present in the margin table"
  let matches_ := t.entries.filter (fun e => e.name == some target)
  match matches_.size with
  | 0 => throw s!"constant '{target}' is not present in the margin table"
  | 1 => return matches_[0]!.address
  | n => throw s!"constant name '{target}' matches {n} distinct addresses in the margin table; specify its 64-hex address"

/-- Produce the canonical compact path-only inclusion proof for `target` in `t`. -/
def prove (t : MarginTable) (target : Address) : Except String MarginProof := do
  if t.entries.size > maxLeaves then
    throw s!"margin table has {t.entries.size} entries, exceeding maximum {maxLeaves}"
  let leaves := t.entries.map (·.address)
  let some idx := leaves.findIdx? (· == target)
    | throw s!"target {target} is not in the margin table"
  let some path := merkleProofCanonical leaves target
    | throw s!"failed to build canonical merkle proof for {target}"
  if path.size > maxDepth then
    throw s!"merkle proof depth {path.size} exceeds maximum {maxDepth}"
  if idx ≥ 2 ^ path.size then
    throw s!"internal error: leaf index {idx} out of range for depth {path.size}"
  let proof : MarginProof := { index := idx.toUInt8, siblings := path.map (·.1) }
  unless proof.verify t.root target do
    throw s!"internal error: generated margin proof failed self-verification against root {t.root}"
  return proof

/-- Produce the canonical embedded-leaf inclusion proof for `target` in `t`
    (requires `t.entries.size ≤ 128` so `depth ≤ 7` and wire size `≤ 257 B`). -/
def proveEmbedded (t : MarginTable) (target : Address) : Except String MarginEmbeddedProof := do
  if t.entries.size > maxEmbeddedLeaves then
    throw s!"embedded-leaf margin proof supports at most {maxEmbeddedLeaves} constants within {fermatMarginBudget} bytes (table has {t.entries.size})"
  let base ← t.prove target
  if base.siblings.size > maxEmbeddedDepth then
    throw s!"embedded-leaf margin proof depth {base.siblings.size} exceeds maximum {maxEmbeddedDepth}"
  let proof : MarginEmbeddedProof :=
    { index := base.index, leaf := target, siblings := base.siblings }
  unless proof.verify t.root do
    throw s!"internal error: generated embedded-leaf margin proof failed self-verification against root {t.root}"
  return proof

/-- Serialize a `MarginTable` to canonical JSON. -/
def toJson (t : MarginTable) : Json :=
  let d := t.depth
  let entriesJson := t.entries.zipIdx.map fun (e, i) =>
    let base : List (String × Json) :=
      [("index", Json.num i), ("address", Json.str (toString e.address))]
    let fields := match e.name with
      | some n => base ++ [("name", Json.str n)]
      | none => base
    Json.mkObj fields
  let baseFields : List (String × Json) :=
    [ ("version", Json.num t.version)
    , ("root", Json.str (toString t.root))
    , ("count", Json.num t.entries.size)
    , ("depth", Json.num d)
    , ("proofBytes", Json.num (1 + 32 * d : Nat))
    ]
  let proofField : List (String × Json) := match t.proof with
    | some p => [("proof", Json.str (toString p))]
    | none => []
  Json.mkObj (baseFields ++ proofField ++ [("entries", Json.arr entriesJson)])

private def requireAddrField (label : String) (s : String) : Except String Address :=
  match Address.fromString s with
  | some a => pure a
  | none => throw s!"margin table: invalid 64-hex {label}: {s}"

/-- Deserialize and validate a `MarginTable` from JSON. Fails closed on
    version mismatch, unsorted/duplicate/overflowing entries, bad hex,
    count/depth mismatch, or root mismatch against recomputed canonical root. -/
def fromJson (j : Json) : Except String MarginTable := do
  let version ← j.getObjValAs? Nat "version"
  if version != 1 then
    throw s!"margin table: unsupported version {version} (expected 1)"
  let rootHex ← j.getObjValAs? String "root"
  let root ← requireAddrField "root" rootHex
  let proof? ← match j.getObjVal? "proof" with
    | .error _ => pure none
    | .ok Json.null => pure none
    | .ok (Json.str s) => some <$> requireAddrField "proof" s
    | .ok _ => throw "margin table: field 'proof' must be a 64-hex string"
  let entriesJson ← j.getObjValAs? (Array Json) "entries"
  if entriesJson.isEmpty then
    throw "margin table: 'entries' must be non-empty"
  if entriesJson.size > maxLeaves then
    throw s!"margin table: {entriesJson.size} entries exceeds maximum {maxLeaves}"
  let mut entries : Array MarginEntry := Array.mkEmpty entriesJson.size
  for (ej, i) in entriesJson.zipIdx do
    match ej.getObjVal? "index" with
    | .ok idxJson =>
      let idx ← idxJson.getNat?
      if idx != i then
        throw s!"margin table: entry {i} has index {idx}, expected {i}"
    | .error _ => pure ()
    let addrHex ← ej.getObjValAs? String "address"
    let addr ← requireAddrField s!"entries[{i}].address" addrHex
    let name? ← match ej.getObjVal? "name" with
      | .error _ => pure none
      | .ok Json.null => pure none
      | .ok (Json.str s) => pure (some s)
      | .ok _ => throw s!"margin table: entries[{i}].name must be a string"
    if i > 0 then
      let prev := entries[i - 1]!.address
      if Address.cmpBytes prev addr != .lt then
        throw s!"margin table: entries are not strictly sorted by address at index {i}"
    entries := entries.push { address := addr, name := name? }
  match j.getObjVal? "count" with
  | .ok cj =>
    let c ← cj.getNat?
    if c != entries.size then
      throw s!"margin table: count {c} does not match entries length {entries.size}"
  | .error _ => pure ()
  let expectedDepth := depthForCount entries.size
  match j.getObjVal? "depth" with
  | .ok dj =>
    let d ← dj.getNat?
    if d != expectedDepth then
      throw s!"margin table: depth {d} does not match canonical depth {expectedDepth}"
  | .error _ => pure ()
  let some computedRoot := merkleRootCanonical (entries.map (·.address))
    | throw "margin table: failed to recompute canonical root"
  if computedRoot != root then
    throw s!"margin table: root mismatch (declared {root}, computed {computedRoot})"
  return { version, root, entries, proof := proof? }

end MarginTable

end Ix.Margin

end
