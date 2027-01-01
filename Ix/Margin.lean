/-
  # Margin: Compact Merkle inclusion proofs for curated constant tables

  Implements amortized marginal inclusion proofs for curated export tables of
  up to 256 constants bound to a committed canonical Merkle root (or a shared
  transparent STARK `CheckEnv` proof over that root).

  ## Canonical compact binary wire format (path-only, up to 256 constants)

  ```text
  [index : UInt8] [sibling_0 : 64 B] ... [sibling_{d-1} : 64 B]
  ```

  - `index` is the 0-based position of the constant in the sorted, deduplicated
    canonical leaf order (`0 ≤ index < 2^d`, `0 ≤ d ≤ 8`). Bit `i` of `index`
    (`(index >>> i) &&& 1 == 1`) is `isLeft` at level `i`, matching
    `Ix.Merkle.merkleProofCanonical`. Unused high bits (`index ≥ 2^d`) are
    refused by the decoder so every proof has a unique canonical encoding.
  - Exact byte size is `1 + 64 * d`:
    - 1 constant (`d = 0`): 1 B
    - 128 constants (`d = 7`): 449 B
    - 256 constants (`d = 8`): **513 B** (`≤ 524 B`, `B2M16` margin budget)

  ## Embedded-leaf option (up to 128 constants)

  When a reader holds only the theorem statement and not the full constant
  record needed to recompute its 64-byte `B2M16` Ixon address (or holds a hidden
  proof commitment), the 64-byte leaf/commitment can be embedded inside the margin:

  ```text
  [index : UInt8] [leaf : 64 B] [sibling_0 : 64 B] ... [sibling_{d-1} : 64 B]
  ```

  - Exact byte size is `65 + 64 * d` (`0 ≤ d ≤ 7`, `index < 2^d`):
    - 128 constants (`d = 7`): **513 B** (`≤ 524 B`, `B2M16` margin budget).
-/
module
public import Ix.Address
public import Ix.Merkle
public import Ix.AssumptionTree
public import Lean.Data.Json
import Init.Data.ByteArray.Lemmas
import Init.Data.Range.Lemmas
import all IxCK.Address.Core
import all Ix.Common
import Ix.CompileCert.Canon.QSortSorted

public section

namespace Ix.Margin

open Lean (Json)
open Ix.Merkle

/-- Maximum number of constants in a path-only margin table (depth ≤ 8, ≤ 513 B). -/
def maxLeaves : Nat := 256

/-- Maximum Merkle tree depth for a path-only margin proof (513 B ≤ 524 B). -/
def maxDepth : Nat := 8

/-- Maximum number of constants in an embedded-leaf margin table (depth ≤ 7, ≤ 513 B). -/
def maxEmbeddedLeaves : Nat := 128

/-- Maximum Merkle tree depth for an embedded-leaf margin proof (513 B ≤ 524 B). -/
def maxEmbeddedDepth : Nat := 7

/-- Margin note budget in bytes (524 bytes for 64-byte `B2M16` digests). -/
def fermatMarginBudget : Nat := 524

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
    `1`-byte leaf index + `depth × 64`-byte sibling hashes (`depth ≤ 8`, ≤ 513 B). -/
structure MarginProof where
  index : UInt8
  siblings : Array Address
  deriving BEq, Repr, Inhabited

/-- Compact canonical Merkle inclusion proof with embedded 64-byte leaf/commitment:
    `1`-byte leaf index + `64`-byte leaf + `depth × 64`-byte sibling hashes
    (`depth ≤ 7`, ≤ 513 B, supporting up to 128 constants within 524 B). -/
structure MarginEmbeddedProof where
  index : UInt8
  leaf : Address
  siblings : Array Address
  deriving BEq, Repr, Inhabited

/-! ## Compact binary wire codecs -/

namespace MarginProof

/-- Canonical depth of this inclusion proof. -/
def depth (p : MarginProof) : Nat := p.siblings.size

/-- Exact serialized wire size in bytes (`1 + 64 * depth`). -/
def wireSize (p : MarginProof) : Nat := 1 + 64 * p.siblings.size

/-- Reconstruct the `Ix.Merkle.MerklePath` from `index` bits and `siblings`. -/
def toMerklePath (p : MarginProof) : MerklePath :=
  p.siblings.zipIdx.map fun (sib, level) =>
    (sib, ((p.index.toNat >>> level) &&& 1) == 1)

/-- Serialize to canonical compact binary wire format (`1 + 64 * depth` bytes).
    Fails closed if `depth > 8`, `index ≥ 2^depth`, or any sibling is not 64 bytes. -/
def ser (p : MarginProof) : Except String ByteArray := do
  if p.siblings.size > maxDepth then
    throw s!"margin proof depth {p.siblings.size} exceeds maximum {maxDepth}"
  if p.index.toNat ≥ 2 ^ p.siblings.size then
    throw s!"margin proof index {p.index.toNat} out of range for depth {p.siblings.size}"
  let mut out := ByteArray.emptyWithCapacity (1 + 64 * p.siblings.size)
  out := out.push p.index
  for (sib, i) in p.siblings.zipIdx do
    if sib.hash.size != 64 then
      throw s!"margin proof sibling {i} has {sib.hash.size} bytes, expected 64"
    out := out.append sib.hash
  return out

/-- Deserialize from canonical compact binary wire format. Fails closed on
    empty input, trailing/truncated bytes, `depth > 8`, or nonzero high index
    bits (`index ≥ 2^depth`). -/
def de (bytes : ByteArray) : Except String MarginProof := do
  if bytes.isEmpty then
    throw "margin proof is empty (expected at least 1 index byte)"
  let bodyLen := bytes.size - 1
  if bodyLen % 64 != 0 then
    throw s!"margin proof has invalid byte length {bytes.size} (expected 1 + 64*depth)"
  let depth := bodyLen / 64
  if depth > maxDepth then
    throw s!"margin proof depth {depth} exceeds maximum {maxDepth} ({bytes.size} bytes)"
  let index := bytes[0]!
  if index.toNat ≥ 2 ^ depth then
    throw s!"margin proof index {index.toNat} sets bits above depth {depth} (non-canonical)"
  let mut siblings : Array Address := Array.mkEmpty depth
  for i in [:depth] do
    let lo := 1 + 64 * i
    siblings := siblings.push ⟨bytes.extract lo (lo + 64)⟩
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

/-- Exact serialized wire size in bytes (`65 + 64 * depth`). -/
def wireSize (p : MarginEmbeddedProof) : Nat := 65 + 64 * p.siblings.size

/-- Reconstruct the `Ix.Merkle.MerklePath` from `index` bits and `siblings`. -/
def toMerklePath (p : MarginEmbeddedProof) : MerklePath :=
  p.siblings.zipIdx.map fun (sib, level) =>
    (sib, ((p.index.toNat >>> level) &&& 1) == 1)

/-- Serialize to canonical embedded-leaf binary wire format (`65 + 64 * depth` bytes).
    Fails closed if `depth > 7`, `index ≥ 2^depth`, or any address is not 64 bytes. -/
def ser (p : MarginEmbeddedProof) : Except String ByteArray := do
  if p.siblings.size > maxEmbeddedDepth then
    throw s!"embedded-leaf margin proof depth {p.siblings.size} exceeds maximum {maxEmbeddedDepth}"
  if p.index.toNat ≥ 2 ^ p.siblings.size then
    throw s!"embedded-leaf margin proof index {p.index.toNat} out of range for depth {p.siblings.size}"
  if p.leaf.hash.size != 64 then
    throw s!"embedded-leaf margin proof leaf has {p.leaf.hash.size} bytes, expected 64"
  let mut out := ByteArray.emptyWithCapacity (65 + 64 * p.siblings.size)
  out := out.push p.index
  out := out.append p.leaf.hash
  for (sib, i) in p.siblings.zipIdx do
    if sib.hash.size != 64 then
      throw s!"embedded-leaf margin proof sibling {i} has {sib.hash.size} bytes, expected 64"
    out := out.append sib.hash
  return out

/-- Deserialize from canonical embedded-leaf binary wire format. Fails closed on
    short input (`< 65` bytes), misaligned byte length, `depth > 7`, or
    nonzero high index bits (`index ≥ 2^depth`). -/
def de (bytes : ByteArray) : Except String MarginEmbeddedProof := do
  if bytes.size < 65 then
    throw s!"embedded-leaf margin proof too short ({bytes.size} bytes, expected at least 65)"
  let bodyLen := bytes.size - 65
  if bodyLen % 64 != 0 then
    throw s!"embedded-leaf margin proof has invalid byte length {bytes.size} (expected 65 + 64*depth)"
  let depth := bodyLen / 64
  if depth > maxEmbeddedDepth then
    throw s!"embedded-leaf margin proof depth {depth} exceeds maximum {maxEmbeddedDepth} ({bytes.size} bytes)"
  let index := bytes[0]!
  if index.toNat ≥ 2 ^ depth then
    throw s!"embedded-leaf margin proof index {index.toNat} sets bits above depth {depth} (non-canonical)"
  let leaf : Address := ⟨bytes.extract 1 65⟩
  let mut siblings : Array Address := Array.mkEmpty depth
  for i in [:depth] do
    let lo := 65 + 64 * i
    siblings := siblings.push ⟨bytes.extract lo (lo + 64)⟩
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

/-- Resolve a target specified as either a 128-char hex address or a constant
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
  | n => throw s!"constant name '{target}' matches {n} distinct addresses in the margin table; specify its 128-hex address"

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
    (requires `t.entries.size ≤ 128` so `depth ≤ 7` and wire size `≤ 513 B`). -/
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
    , ("proofBytes", Json.num (1 + 64 * d : Nat))
    ]
  let proofField : List (String × Json) := match t.proof with
    | some p => [("proof", Json.str (toString p))]
    | none => []
  Json.mkObj (baseFields ++ proofField ++ [("entries", Json.arr entriesJson)])

private def requireAddrField (label : String) (s : String) : Except String Address :=
  match Address.fromString s with
  | some a => pure a
  | none => throw s!"margin table: invalid 128-hex {label}: {s}"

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
    | .ok _ => throw "margin table: field 'proof' must be a 128-hex string"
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

/-! ## Soundness, binding, and non-vacuity theorems -/

private theorem addr_beq_iff (a b : Address) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp only [BEq.beq, instBEqAddress.beq, ByteArray.beq, Address.mk.injEq, ByteArray.mk.injEq,
    Array.isEqv_eq_decide]
  simp [Array.ext_iff]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun i hi _ => f i hi⟩, fun ⟨h, f⟩ => ⟨h, fun i hi => f i hi (h ▸ hi)⟩⟩

private theorem ord_bne_eq_false_iff (a b : Ordering) : (a != b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem depthForCount_go_eq (k acc : Nat) :
    depthForCount.go k acc = acc + canonicalDepth k := by
  unfold depthForCount.go
  rw [canonicalDepth_eq]
  split
  · simp
  · rename_i hgt
    have ih := depthForCount_go_eq ((k + 1) / 2) (acc + 1)
    omega
termination_by k
decreasing_by omega

/-- `depthForCount` agrees with `Ix.Merkle.canonicalDepth` for all counts. -/
theorem depthForCount_eq_canonicalDepth (n : Nat) : depthForCount n = canonicalDepth n := by
  unfold depthForCount
  split
  · rename_i hle
    rw [canonicalDepth_eq]
    simp [hle]
  · rw [depthForCount_go_eq, Nat.zero_add]

private theorem mod_two_mul (q p : Nat) (hp : 0 < p) :
    2 * ((q / 2) % p) + q % 2 = q % (2 * p) := by
  have hd1 := Nat.div_add_mod q 2
  have hd2 := Nat.div_add_mod (q / 2) p
  have hm1 : q % 2 < 2 := Nat.mod_lt q (by omega)
  have hm2 : (q / 2) % p < p := Nat.mod_lt (q / 2) hp
  have hq : q = (2 * p) * ((q / 2) / p) + (2 * ((q / 2) % p) + q % 2) := by
    rw [Nat.mul_assoc]; omega
  have hlt : 2 * ((q / 2) % p) + q % 2 < 2 * p := by omega
  have h := Nat.mul_add_mod (2 * p) ((q / 2) / p) (2 * ((q / 2) % p) + q % 2)
  rw [← hq, Nat.mod_eq_of_lt hlt] at h
  exact h.symm

private theorem map_zipIdx_foldr_bits (idx shift : Nat) (l : List Address) :
    (l.zipIdx shift).foldr
      (fun (x : Address × Nat) acc => 2 * acc + if ((idx >>> x.2) &&& 1) == 1 then 1 else 0) 0 =
      (idx >>> shift) % 2 ^ l.length := by
  induction l generalizing shift with
  | nil =>
    simp only [List.zipIdx_nil, List.foldr_nil, List.length_nil, Nat.pow_zero, Nat.mod_one]
  | cons _ tl ih =>
    simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons]
    rw [ih (shift + 1), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hdiv : idx / 2 ^ (shift + 1) = (idx / 2 ^ shift) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.pow_succ, Nat.mul_comm (2 ^ tl.length) 2]
    have hbit : (if ((idx / 2 ^ shift) % 2 == 1) = true then 1 else 0) = (idx / 2 ^ shift) % 2 := by
      have hm : (idx / 2 ^ shift) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases h : (idx / 2 ^ shift) % 2 with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
    rw [hbit]
    exact mod_two_mul (idx / 2 ^ shift) (2 ^ tl.length) (Nat.two_pow_pos tl.length)

private theorem list_getElem_map_zipIdx (idx shift : Nat) (l : List Address) :
    ((l.zipIdx shift).map fun (sib, level) => (sib, ((idx >>> level) &&& 1) == 1)).foldr
      (fun (_, isLeft) acc => 2 * acc + if isLeft then 1 else 0) 0 =
      (idx >>> shift) % 2 ^ l.length := by
  rw [List.foldr_map]
  exact map_zipIdx_foldr_bits idx shift l

namespace MarginProof

/-- `toMerklePath` preserves the sibling count (depth). -/
theorem toMerklePath_size (p : MarginProof) : p.toMerklePath.size = p.siblings.size := by
  simp [toMerklePath]

/-- `pathIndex` recovers `p.index.toNat` whenever `p.index.toNat < 2 ^ p.siblings.size`. -/
theorem pathIndex_toMerklePath (p : MarginProof) (h : p.index.toNat < 2 ^ p.siblings.size) :
    pathIndex p.toMerklePath = p.index.toNat := by
  rw [pathIndex_eq_foldr, toMerklePath, ← Array.foldr_toList, Array.toList_map,
    Array.toList_zipIdx, list_getElem_map_zipIdx]
  simp only [Nat.shiftRight_zero, Array.length_toList]
  exact Nat.mod_eq_of_lt h

/-- Direction bits of `toMerklePath` are determined solely by `index` and `siblings.size`. -/
theorem toMerklePath_dirs_eq (p₁ p₂ : MarginProof)
    (hidx : p₁.index = p₂.index) (hsz : p₁.siblings.size = p₂.siblings.size) :
    p₁.toMerklePath.map (·.2) = p₂.toMerklePath.map (·.2) := by
  apply Array.ext
  · simp [toMerklePath, hsz]
  · intro i hi _
    simp [toMerklePath, hidx]

/-- Exact characterization of `MarginProof.verify` in terms of bounds and `verifyMerkleProof`. -/
theorem verify_iff (root leaf : Address) (p : MarginProof) :
    MarginProof.verify root leaf p = true ↔
      p.siblings.size ≤ maxDepth ∧
      p.index.toNat < 2 ^ p.siblings.size ∧
      verifyMerkleProof root leaf p.toMerklePath = true := by
  unfold verify
  by_cases hd : p.siblings.size > maxDepth
  · simp [hd]; omega
  · by_cases hi : p.index.toNat ≥ 2 ^ p.siblings.size
    · simp [hd, hi]; omega
    · simp only [hd, hi, Bool.or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hv => ⟨by omega, by omega, hv⟩, fun ⟨_, _, hv⟩ => hv⟩

/-- Exact characterization of `MarginProof.verify` showing the folded `leafHash`/`nodeHash` root. -/
theorem verify_iff_eval (root leaf : Address) (p : MarginProof) :
    MarginProof.verify root leaf p = true ↔
      p.siblings.size ≤ maxDepth ∧
      p.index.toNat < 2 ^ p.siblings.size ∧
      evalMerklePath (leafHash leaf) p.toMerklePath = root := by
  rw [verify_iff, verifyMerkleProof_iff]

/-- Every accepted path-only margin proof fits in 513 bytes (`≤ fermatMarginBudget`). -/
theorem verify_wireSize_le (root leaf : Address) (p : MarginProof)
    (hver : MarginProof.verify root leaf p = true) :
    p.wireSize ≤ 513 ∧ p.wireSize ≤ fermatMarginBudget := by
  have hd := ((verify_iff root leaf p).mp hver).1
  unfold wireSize maxDepth fermatMarginBudget at *
  omega

/-- `MarginProof.verify` rejects any proof with depth exceeding `maxDepth`. -/
theorem verify_rejects_deep (root leaf : Address) (p : MarginProof)
    (hd : p.siblings.size > maxDepth) : MarginProof.verify root leaf p = false := by
  unfold verify
  simp [hd]

/-- `MarginProof.verify` rejects any proof with `index ≥ 2 ^ siblings.size`. -/
theorem verify_rejects_oob (root leaf : Address) (p : MarginProof)
    (hi : p.index.toNat ≥ 2 ^ p.siblings.size) : MarginProof.verify root leaf p = false := by
  unfold verify
  simp [hi]

/-- **Soundness against `Ix.Merkle.merkleRootCanonical`** (strictly sorted
    `leaves`, `leaves.size ≤ 512`): an accepted `MarginProof` either yields exact
    inclusion `leaves[p.index.toNat]? = some leaf` at canonical depth
    `depthForCount leaves.size`, or `extractCanonicalBreak` returns a concrete
    `Address.blake3` collision or zero-sentinel preimage. -/
theorem verify_merkleRootCanonical (leaves : Array Address) (root leaf : Address)
    (p : MarginProof)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hver : MarginProof.verify root leaf p = true) :
    match extractCanonicalBreak leaves leaf p.toMerklePath with
    | none => leaves[p.index.toNat]? = some leaf ∧ p.siblings.size = depthForCount leaves.size
    | some hb => hb.Valid := by
  obtain ⟨_, hi, hvm⟩ := (verify_iff root leaf p).mp hver
  have h := verifyMerkleProof_merkleRootCanonical leaves root leaf p.toMerklePath
    hsorted hsize hroot hvm
  rw [pathIndex_toMerklePath p hi, toMerklePath_size, ← depthForCount_eq_canonicalDepth] at h
  exact h

/-- **Collision-only soundness** when `p.siblings.size = depthForCount leaves.size`
    and `p.index.toNat < leaves.size`: no `zeroAddress` padding slot can be hit,
    so `extractCanonicalCollision` returns either `none` (proving
    `leaves[p.index.toNat]? = some leaf`) or two distinct `Address.blake3`
    preimages `(a, b)`. -/
theorem verify_sound (leaves : Array Address) (root leaf : Address) (p : MarginProof)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hdepth : p.siblings.size = depthForCount leaves.size)
    (hidx : p.index.toNat < leaves.size)
    (hver : MarginProof.verify root leaf p = true) :
    match extractCanonicalCollision leaves leaf p.toMerklePath with
    | none => leaves[p.index.toNat]? = some leaf
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  obtain ⟨_, hi, hvm⟩ := (verify_iff root leaf p).mp hver
  have hpi := pathIndex_toMerklePath p hi
  have h := verifyMerkleProof_merkleRootCanonical_collision leaves root leaf p.toMerklePath
    hsorted hsize hroot
    (by rw [toMerklePath_size, hdepth, depthForCount_eq_canonicalDepth])
    (by rw [hpi]; exact hidx)
    hvm
  rwa [hpi] at h

/-- **Singleton canonical-root soundness (collision-only for all depths/indices):**
    against `merkleRootCanonical #[a] = some root`, an accepted `MarginProof`
    either proves `leaf = a ∧ p.index = 0 ∧ p.siblings = #[]` or
    `extractPathCollision a #[] leaf p.toMerklePath` exhibits two distinct
    `Address.blake3` preimages. -/
theorem verify_singleton (a root leaf : Address) (p : MarginProof)
    (hroot : merkleRootCanonical #[a] = some root)
    (hver : MarginProof.verify root leaf p = true) :
    match extractPathCollision a #[] leaf p.toMerklePath with
    | none => leaf = a ∧ p.index = 0 ∧ p.siblings = #[]
    | some (x, y) => x ≠ y ∧ Address.blake3 x = Address.blake3 y := by
  rw [merkleRootCanonical_singleton, Option.some.injEq] at hroot
  subst hroot
  obtain ⟨_, hi, hvm⟩ := (verify_iff _ leaf p).mp hver
  have ha : verifyMerkleProof (leafHash a) a #[] = true := by
    rw [verifyMerkleProof_iff, evalMerklePath_empty]
  by_cases hsz : p.siblings.size = 0
  · have hsibs : p.siblings = #[] := Array.eq_empty_of_size_eq_zero hsz
    have hidx0 : p.index = 0 := by
      rw [hsz, Nat.pow_zero] at hi
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change p.index.toNat = (0 : UInt8).toNat
        have h0 : (0 : UInt8).toNat = 0 := rfl
        omega))
    have hpath : p.toMerklePath = #[] := by simp [toMerklePath, hsibs]
    have hb := verifyMerkleProof_binding (leafHash a) a leaf #[] p.toMerklePath
      (by simp [hpath]) ha hvm
    cases hx : extractPathCollision a #[] leaf p.toMerklePath with
    | none =>
      rw [hx] at hb
      exact ⟨hb.1.symm, hidx0, hsibs⟩
    | some xy =>
      rw [hx] at hb
      exact hb
  · have hpre_ne : (p.toMerklePath.map (·.2)).toList ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [toMerklePath] at this
      exact hsz (by simp [this])
    have hp := verifyMerkleProof_prefix_collision (leafHash a) a leaf #[] p.toMerklePath
      (p.toMerklePath.map (·.2)).toList hpre_ne (by simp) ha hvm
    cases hx : extractPathCollision a #[] leaf p.toMerklePath with
    | none => rw [hx] at hp; exact False.elim hp
    | some xy => rw [hx] at hp; exact hp

/-- **Two-proof binding:** two accepted `MarginProof`s under the same root with
    equal `index` and `siblings.size` agree on `leaf` and all `siblings`, or
    `extractPathCollision` exhibits two distinct `Address.blake3` preimages. -/
theorem verify_binding (root leaf₁ leaf₂ : Address) (p₁ p₂ : MarginProof)
    (hidx : p₁.index = p₂.index) (hsz : p₁.siblings.size = p₂.siblings.size)
    (h₁ : MarginProof.verify root leaf₁ p₁ = true)
    (h₂ : MarginProof.verify root leaf₂ p₂ = true) :
    match extractPathCollision leaf₁ p₁.toMerklePath leaf₂ p₂.toMerklePath with
    | none => leaf₁ = leaf₂ ∧ p₁ = p₂
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have hvm1 := ((verify_iff root leaf₁ p₁).mp h₁).2.2
  have hvm2 := ((verify_iff root leaf₂ p₂).mp h₂).2.2
  have hb := verifyMerkleProof_binding root leaf₁ leaf₂ p₁.toMerklePath p₂.toMerklePath
    (toMerklePath_dirs_eq p₁ p₂ hidx hsz) hvm1 hvm2
  cases hx : extractPathCollision leaf₁ p₁.toMerklePath leaf₂ p₂.toMerklePath with
  | none =>
    rw [hx] at hb
    refine ⟨hb.1, ?_⟩
    cases p₁ with | mk i₁ s₁ =>
    cases p₂ with | mk i₂ s₂ =>
    simp only at hidx hsz ⊢
    subst hidx
    congr 1
    apply Array.ext hsz
    intro k hk1 hk2
    have hmap := congrArg (fun a => a.map (·.1)) hb.2
    have hk := congrArg (fun a => a[k]?) hmap
    simpa [toMerklePath, hk1, hk2] using hk
  | some ab =>
    rw [hx] at hb
    exact hb

/-- **Domain-separated depth binding:** if `p₁` terminates at an internal ancestor
    of `p₂` (`p₁.siblings.size < p₂.siblings.size` and
    `p₁.index.toNat = p₂.index.toNat >>> (p₂.siblings.size - p₁.siblings.size)`),
    then `extractPathCollision` always exhibits two distinct `Address.blake3`
    preimages. -/
theorem verify_prefix_collision (root leaf₁ leaf₂ : Address) (p₁ p₂ : MarginProof)
    (hlt : p₁.siblings.size < p₂.siblings.size)
    (hpref : p₁.index.toNat = p₂.index.toNat >>> (p₂.siblings.size - p₁.siblings.size))
    (h₁ : MarginProof.verify root leaf₁ p₁ = true)
    (h₂ : MarginProof.verify root leaf₂ p₂ = true) :
    match extractPathCollision leaf₁ p₁.toMerklePath leaf₂ p₂.toMerklePath with
    | none => False
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have hvm1 := ((verify_iff root leaf₁ p₁).mp h₁).2.2
  have hvm2 := ((verify_iff root leaf₂ p₂).mp h₂).2.2
  let k := p₂.siblings.size - p₁.siblings.size
  let pre := (p₂.toMerklePath.map (·.2)).toList.take k
  have hpre_len : pre.length = k := by simp [pre, toMerklePath]; omega
  have hpre_ne : pre ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [hpre_len, k] at this
    omega
  have hdirs : (p₂.toMerklePath.map (·.2)).toList = pre ++ (p₁.toMerklePath.map (·.2)).toList := by
    apply List.ext_getElem
    · simp [pre, toMerklePath, k]; omega
    · intro i hi1 hi2
      by_cases hik : i < k
      · rw [List.getElem_append_left (by omega : i < pre.length)]
        simp [pre]
      · have hi1' : i < p₂.siblings.size := by simpa [toMerklePath] using hi1
        have hsub : i - k < p₁.siblings.size := by omega
        rw [List.getElem_append_right (by omega : pre.length ≤ i)]
        simp only [hpre_len, Array.getElem_toList, Array.getElem_map, toMerklePath,
          Array.getElem_zipIdx, Nat.zero_add, hpref]
        have hsr : (p₂.index.toNat >>> k) >>> (i - k) = p₂.index.toNat >>> i := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hsr]
  exact verifyMerkleProof_prefix_collision root leaf₁ leaf₂ p₁.toMerklePath p₂.toMerklePath
    pre hpre_ne hdirs hvm1 hvm2

end MarginProof

namespace MarginEmbeddedProof

/-- Underlying path-only `MarginProof` shares `toMerklePath` definitionally. -/
theorem toMerklePath_eq (p : MarginEmbeddedProof) :
    p.toMerklePath = ({ index := p.index, siblings := p.siblings } : MarginProof).toMerklePath := by
  rfl

/-- Exact equivalence between `MarginEmbeddedProof.verify` and `MarginProof.verify`
    at `p.leaf` (with the tighter `maxEmbeddedDepth = 7` bound). -/
theorem verify_iff (root : Address) (p : MarginEmbeddedProof) :
    MarginEmbeddedProof.verify root p = true ↔
      p.siblings.size ≤ maxEmbeddedDepth ∧
      MarginProof.verify root p.leaf { index := p.index, siblings := p.siblings } = true := by
  rw [MarginProof.verify_iff]
  unfold verify maxEmbeddedDepth maxDepth
  dsimp only
  by_cases hd : p.siblings.size > 7
  · simp [hd]; omega
  · by_cases hi : p.index.toNat ≥ 2 ^ p.siblings.size
    · simp [hd, hi]; omega
    · simp only [hd, hi, Bool.or_self, decide_false, Bool.false_eq_true, ↓reduceIte, toMerklePath_eq]
      exact ⟨fun hv => ⟨by omega, by omega, by omega, hv⟩, fun ⟨_, _, _, hv⟩ => hv⟩

/-- Every accepted embedded-leaf margin proof fits in 513 bytes (`≤ fermatMarginBudget`). -/
theorem verify_wireSize_le (root : Address) (p : MarginEmbeddedProof)
    (hver : MarginEmbeddedProof.verify root p = true) :
    p.wireSize ≤ 513 ∧ p.wireSize ≤ fermatMarginBudget := by
  have hd := ((verify_iff root p).mp hver).1
  unfold wireSize maxEmbeddedDepth fermatMarginBudget at *
  omega

/-- **Soundness of `MarginEmbeddedProof.verify` against `merkleRootCanonical`**
    (strictly sorted `leaves`, `leaves.size ≤ 512`). -/
theorem verify_merkleRootCanonical (leaves : Array Address) (root : Address)
    (p : MarginEmbeddedProof)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hver : MarginEmbeddedProof.verify root p = true) :
    match extractCanonicalBreak leaves p.leaf p.toMerklePath with
    | none => leaves[p.index.toNat]? = some p.leaf ∧ p.siblings.size = depthForCount leaves.size
    | some hb => hb.Valid := by
  have hmp := ((verify_iff root p).mp hver).2
  simpa [toMerklePath_eq] using
    MarginProof.verify_merkleRootCanonical leaves root p.leaf
      { index := p.index, siblings := p.siblings } hsorted hsize hroot hmp

/-- **Collision-only soundness of `MarginEmbeddedProof.verify`** when
    `p.siblings.size = depthForCount leaves.size` and `p.index.toNat < leaves.size`. -/
theorem verify_sound (leaves : Array Address) (root : Address) (p : MarginEmbeddedProof)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hdepth : p.siblings.size = depthForCount leaves.size)
    (hidx : p.index.toNat < leaves.size)
    (hver : MarginEmbeddedProof.verify root p = true) :
    match extractCanonicalCollision leaves p.leaf p.toMerklePath with
    | none => leaves[p.index.toNat]? = some p.leaf
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have hmp := ((verify_iff root p).mp hver).2
  simpa [toMerklePath_eq] using
    MarginProof.verify_sound leaves root p.leaf
      { index := p.index, siblings := p.siblings } hsorted hsize hroot hdepth hidx hmp

/-- **Two-proof binding** for `MarginEmbeddedProof.verify` at equal `index` and depth. -/
theorem verify_binding (root : Address) (p₁ p₂ : MarginEmbeddedProof)
    (hidx : p₁.index = p₂.index) (hsz : p₁.siblings.size = p₂.siblings.size)
    (h₁ : MarginEmbeddedProof.verify root p₁ = true)
    (h₂ : MarginEmbeddedProof.verify root p₂ = true) :
    match extractPathCollision p₁.leaf p₁.toMerklePath p₂.leaf p₂.toMerklePath with
    | none => p₁ = p₂
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have hmp1 := ((verify_iff root p₁).mp h₁).2
  have hmp2 := ((verify_iff root p₂).mp h₂).2
  have hb := MarginProof.verify_binding root p₁.leaf p₂.leaf
    { index := p₁.index, siblings := p₁.siblings }
    { index := p₂.index, siblings := p₂.siblings } hidx hsz hmp1 hmp2
  rw [toMerklePath_eq p₁, toMerklePath_eq p₂]
  cases hx : extractPathCollision p₁.leaf _ p₂.leaf _ with
  | none =>
    rw [hx] at hb
    cases p₁; cases p₂
    rcases hb with ⟨hl, hp⟩
    dsimp only at hl
    simp only [MarginProof.mk.injEq] at hp
    simp only [hl, hp.1, hp.2]
  | some ab =>
    rw [hx] at hb
    exact hb

end MarginEmbeddedProof

/-! ### `Address.cmpBytes` order laws and `MarginTable` construction invariants -/

private theorem cmpBytes_loop (x y : ByteArray) (n : Nat) (hmin : n = min x.size y.size) :
    ∀ (m k : Nat), k + m = n →
      (match forIn (m := Id) (List.range' k m 1) ((none : Option Ordering), ())
          (fun i _ =>
            if x[i]! < y[i]! then pure (ForInStep.done (some .lt, ()))
            else if y[i]! < x[i]! then pure (ForInStep.done (some .gt, ()))
            else pure (ForInStep.yield (none, ()))) with
      | (some r, _) => r
      | (none, _) => compare x.size y.size) =
      compare (x.data.toList.drop k) (y.data.toList.drop k) := by
  intro m
  induction m with
  | zero =>
    intro k _
    have hkn : k = n := by omega
    subst k
    simp only [List.range'_zero, List.forIn_nil, pure]
    by_cases hle : x.size ≤ y.size
    · have hdx : x.data.toList.drop n = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; change x.size ≤ n; omega)
      rw [hdx]
      by_cases heq : x.size = y.size
      · have hdy : y.data.toList.drop n = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; change y.size ≤ n; omega)
        rw [hdy, heq]
        simp [compare, compareOfLessAndEq]; rfl
      · have hlt : x.size < y.size := by omega
        have hny : n < y.data.size := by change n < y.size; omega
        have hdy : y.data.toList.drop n = y.data[n]'hny :: y.data.toList.drop (n + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hny)]; rfl
        rw [hdy]
        simp [compare, compareOfLessAndEq, hlt]; rfl
    · have hnx : n < x.data.size := by change n < x.size; omega
      have hdx : x.data.toList.drop n = x.data[n]'hnx :: x.data.toList.drop (n + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hnx)]; rfl
      have hdy : y.data.toList.drop n = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; change y.size ≤ n; omega)
      rw [hdx, hdy]
      simp [compare, compareOfLessAndEq, show ¬ x.size < y.size by omega,
        show ¬ x.size = y.size by omega]; rfl
  | succ m ih =>
    intro k _
    have hkx : k < x.size := by omega
    have hky : k < y.size := by omega
    have hkx' : k < x.data.size := hkx
    have hky' : k < y.data.size := hky
    rw [List.range'_succ]
    have hdx : x.data.toList.drop k = x.data[k]'hkx' :: x.data.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hkx')]; rfl
    have hdy : y.data.toList.drop k = y.data[k]'hky' :: y.data.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hky')]; rfl
    have hgx : x[k]! = x.data[k]'hkx' := by
      rw [getElem!_pos x k hkx]; rfl
    have hgy : y[k]! = y.data[k]'hky' := by
      rw [getElem!_pos y k hky]; rfl
    rw [hdx, hdy]
    simp only [List.forIn_cons, hgx, hgy]
    by_cases h1 : x.data[k]'hkx' < y.data[k]'hky'
    · simp only [h1, ↓reduceIte]
      change Ordering.lt = match compare (x.data[k]'hkx') (y.data[k]'hky') with
        | .eq => compare (x.data.toList.drop (k + 1)) (y.data.toList.drop (k + 1))
        | c => c
      simp [compare, compareOfLessAndEq, h1]
    · by_cases h2 : y.data[k]'hky' < x.data[k]'hkx'
      · have hne : x.data[k]'hkx' ≠ y.data[k]'hky' := fun h => by
          rw [h, UInt8.lt_iff_toNat_lt] at h2; omega
        simp only [h1, h2, ↓reduceIte]
        change Ordering.gt = match compare (x.data[k]'hkx') (y.data[k]'hky') with
          | .eq => compare (x.data.toList.drop (k + 1)) (y.data.toList.drop (k + 1))
          | c => c
        simp [compare, compareOfLessAndEq, h1, hne]
      · have heq : x.data[k]'hkx' = y.data[k]'hky' := by
          rw [UInt8.lt_iff_toNat_lt] at h1 h2
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            change (x.data[k]'hkx').toNat = (y.data[k]'hky').toNat; omega))
        simp only [h1, h2, ↓reduceIte, bind, pure]
        have hrec := ih (k + 1) (by omega)
        change (match forIn (m := Id) (List.range' (k + 1) m 1) ((none : Option Ordering), ())
            (fun i _ =>
              if x[i]! < y[i]! then pure (ForInStep.done (some .lt, ()))
              else if y[i]! < x[i]! then pure (ForInStep.done (some .gt, ()))
              else pure (ForInStep.yield (none, ()))) with
          | (some r, _) => r
          | (none, _) => compare x.size y.size) = _
        rw [hrec, heq]
        have hcons : compare (y.data[k]'hky' :: x.data.toList.drop (k + 1))
            (y.data[k]'hky' :: y.data.toList.drop (k + 1)) =
            compare (x.data.toList.drop (k + 1)) (y.data.toList.drop (k + 1)) := by
          change (match compare (y.data[k]'hky') (y.data[k]'hky') with | .eq => _ | c => c) = _
          have hne_lt : ¬ (y.data[k]'hky' < y.data[k]'hky') := by rw [UInt8.lt_iff_toNat_lt]; omega
          simp [compare, compareOfLessAndEq, hne_lt]
        exact hcons.symm

private theorem cmpBytes_eq_compare (a b : Address) :
    a.cmpBytes b = compare a.hash.data.toList b.hash.data.toList := by
  unfold Address.cmpBytes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have h := cmpBytes_loop a.hash b.hash (min a.hash.size b.hash.size) rfl
    (min a.hash.size b.hash.size) 0 (Nat.zero_add _)
  rw [List.drop_zero, List.drop_zero] at h
  generalize hfi : forIn (m := Id) (List.range' 0 (min a.hash.size b.hash.size) 1)
      ((none : Option Ordering), ())
      (fun i _ =>
        if a.hash[i]! < b.hash[i]! then pure (ForInStep.done (some .lt, ()))
        else if b.hash[i]! < a.hash[i]! then pure (ForInStep.done (some .gt, ()))
        else pure (ForInStep.yield (none, ()))) = r at h ⊢
  rcases r with ⟨r?, u⟩
  cases r? <;> exact h

private theorem uint8_cmp_eq (a b : UInt8) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

private theorem list_cmp_self : ∀ l : List UInt8, compare l l = .eq
  | [] => rfl
  | a :: t => by
    change (match compare a a with | .eq => compare t t | c => c) = .eq
    have hnl : ¬ a < a := by rw [UInt8.lt_iff_toNat_lt]; omega
    simp only [uint8_cmp_eq, hnl, ↓reduceIte]
    exact list_cmp_self t

private theorem list_cmp_eq_iff : ∀ l₁ l₂ : List UInt8, compare l₁ l₂ = .eq ↔ l₁ = l₂
  | [], [] => by constructor <;> intro _ <;> rfl
  | [], _ :: _ => by constructor <;> intro h <;> cases h
  | _ :: _, [] => by constructor <;> intro h <;> cases h
  | a :: t₁, b :: t₂ => by
    change (match compare a b with | .eq => compare t₁ t₂ | c => c) = .eq ↔ _
    rw [uint8_cmp_eq]
    by_cases h1 : a < b
    · have hne : a ≠ b := fun h => by rw [h, UInt8.lt_iff_toNat_lt] at h1; omega
      simp [h1, hne]
    · by_cases h2 : a = b
      · subst h2
        simp only [h1, ↓reduceIte, List.cons.injEq, true_and]
        exact list_cmp_eq_iff t₁ t₂
      · simp [h1, h2]

private theorem list_cmp_swap : ∀ l₁ l₂ : List UInt8, (compare l₁ l₂).swap = compare l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: t₁, b :: t₂ => by
    change (match compare a b with | .eq => compare t₁ t₂ | c => c).swap =
      match compare b a with | .eq => compare t₂ t₁ | c => c
    rw [uint8_cmp_eq, uint8_cmp_eq]
    by_cases h1 : a < b
    · have h2 : ¬ b < a := by rw [UInt8.lt_iff_toNat_lt] at h1 ⊢; omega
      have hne : b ≠ a := fun h => by rw [h, UInt8.lt_iff_toNat_lt] at h1; omega
      simp [h1, h2, hne, Ordering.swap]
    · by_cases h2 : a = b
      · subst h2
        simp only [h1, ↓reduceIte]
        exact list_cmp_swap t₁ t₂
      · have h3 : b < a := by
          rw [UInt8.lt_iff_toNat_lt] at h1 ⊢
          have : a.toNat ≠ b.toNat := fun h => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          omega
        simp [h1, h2, h3, Ordering.swap]

private theorem list_cmp_trans_lt :
    ∀ l₁ l₂ l₃ : List UInt8, compare l₁ l₂ = .lt → compare l₂ l₃ = .lt → compare l₁ l₃ = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: t₁, b :: t₂, c :: t₃, h1, h2 => by
    change (match compare a b with | .eq => compare t₁ t₂ | o => o) = .lt at h1
    change (match compare b c with | .eq => compare t₂ t₃ | o => o) = .lt at h2
    change (match compare a c with | .eq => compare t₁ t₃ | o => o) = .lt
    rw [uint8_cmp_eq] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have hac : a < c := by rw [UInt8.lt_iff_toNat_lt] at *; omega
        simp [hac]
      · by_cases heq : b = c
        · subst heq; simp [hab]
        · simp [hbc, heq] at h2
    · by_cases heq1 : a = b
      · subst heq1
        simp only [hab, ↓reduceIte] at h1
        by_cases hbc : a < c
        · simp [hbc]
        · by_cases heq2 : a = c
          · subst heq2
            simp only [hbc, ↓reduceIte] at h2 ⊢
            exact list_cmp_trans_lt t₁ t₂ t₃ h1 h2
          · simp [hbc, heq2] at h2
      · simp [hab, heq1] at h1

private theorem cmpBytes_self (a : Address) : a.cmpBytes a = .eq := by
  rw [cmpBytes_eq_compare]; exact list_cmp_self _

private theorem cmpBytes_eq_iff (a b : Address) : a.cmpBytes b = .eq ↔ a = b := by
  rw [cmpBytes_eq_compare, list_cmp_eq_iff]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp [Array.toList_inj]

private theorem cmpBytes_swap (a b : Address) : (a.cmpBytes b).swap = b.cmpBytes a := by
  rw [cmpBytes_eq_compare, cmpBytes_eq_compare]; exact list_cmp_swap _ _

private theorem cmpBytes_trans_lt {a b c : Address}
    (hab : a.cmpBytes b = .lt) (hbc : b.cmpBytes c = .lt) : a.cmpBytes c = .lt := by
  rw [cmpBytes_eq_compare] at hab hbc ⊢; exact list_cmp_trans_lt _ _ _ hab hbc

private theorem entryLt_irrefl (a : MarginEntry) :
    MarginTable.entryLt a a = false := by
  unfold MarginTable.entryLt
  rw [cmpBytes_self]
  cases a.name with
  | none => rfl
  | some s => exact decide_eq_false (show ¬ s < s from Std.lt_irrefl)

private theorem entryLt_trans (a b c : MarginEntry)
    (hab : MarginTable.entryLt a b = true) (hbc : MarginTable.entryLt b c = true) :
    MarginTable.entryLt a c = true := by
  unfold MarginTable.entryLt at hab hbc ⊢
  cases h1 : Address.cmpBytes a.address b.address
  · rw [h1] at hab
    cases h2 : Address.cmpBytes b.address c.address
    · rw [cmpBytes_trans_lt h1 h2]
    · have heq := (cmpBytes_eq_iff _ _).mp h2
      rw [← heq, h1]
    · rw [h2] at hbc; cases hbc
  · have heq := (cmpBytes_eq_iff _ _).mp h1
    rw [heq]
    cases h2 : Address.cmpBytes b.address c.address
    · rfl
    · rw [h1] at hab
      rw [h2] at hbc
      cases ha : a.name <;> cases hb : b.name <;> cases hc : c.name <;>
        simp only [ha, hb, hc, Bool.false_eq_true, decide_eq_true_eq] at hab hbc ⊢
      exact Std.lt_trans hab hbc
    · rw [h2] at hbc; cases hbc
  · rw [h1] at hab; cases hab

private theorem addr_not_gt_of_entryLt_false {a b : MarginEntry}
    (h : MarginTable.entryLt b a = false) :
    a.address = b.address ∨ a.address.cmpBytes b.address = .lt := by
  cases hc : a.address.cmpBytes b.address
  · exact Or.inr rfl
  · exact Or.inl ((cmpBytes_eq_iff _ _).mp hc)
  · have hswap : b.address.cmpBytes a.address = .lt := by
      rw [← cmpBytes_swap, hc]; rfl
    unfold MarginTable.entryLt at h
    rw [hswap] at h
    cases h

private theorem forIn_except_inv {α β ε : Type} (l : List α) (k : Nat) (b res : β)
    (P : Nat → β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (hstep : ∀ i (hi : i < l.length) cur b',
      P (k + i) cur → f l[i] cur = .ok (.yield b') → P (k + i + 1) b')
    (hndone : ∀ i (hi : i < l.length) cur b',
      P (k + i) cur → f l[i] cur = .ok (.done b') → False)
    (hinit : P k b)
    (hrun : forIn (m := Except ε) l b f = .ok res) :
    P (k + l.length) res := by
  induction l generalizing k b with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun; simpa using hinit
  | cons a tl ih =>
    simp only [List.forIn_cons, bind, Except.bind] at hrun
    cases hf : f a b with
    | error e => rw [hf] at hrun; cases hrun
    | ok step =>
      rw [hf] at hrun
      cases step with
      | done b' =>
        exact False.elim (hndone 0 (by simp) b b' (by simpa using hinit) (by simpa using hf))
      | yield b' =>
        have hb' : P (k + 1) b' := hstep 0 (by simp) b b' (by simpa using hinit) (by simpa using hf)
        have hrec := ih (k + 1) b'
          (fun i hi cur nxt hp hy => by
            have this := hstep (i + 1) (by simp; omega) cur nxt
              (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hp) hy
            rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega]; exact this)
          (fun i hi cur nxt hp hd =>
            hndone (i + 1) (by simp; omega) cur nxt
              (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hp) hd)
          hb' hrun
        simpa [Nat.add_assoc, Nat.add_comm 1 tl.length] using hrec

private theorem throwThe_except {α : Type} (s : String) :
    (throwThe String s : Except String α) = .error s := rfl

namespace MarginTable

/-- Every `MarginTable` returned by `MarginTable.build` is non-empty, respects
    `limit ≤ maxLeaves`, commits to `merkleRootCanonical` of its entries, and is
    strictly sorted by `Address.cmpBytes`. -/
theorem build_spec (entries : Array MarginEntry) (proof? : Option Address) (limit : Nat)
    (t : MarginTable) (hbuild : MarginTable.build entries proof? limit = .ok t) :
    0 < t.entries.size ∧
    t.entries.size ≤ limit ∧
    t.entries.size ≤ maxLeaves ∧
    merkleRootCanonical (t.entries.map (·.address)) = some t.root ∧
    ∀ i (hi : i + 1 < t.entries.size),
      t.entries[i].address.cmpBytes t.entries[i + 1].address = .lt := by
  unfold build at hbuild
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe_except] at hbuild
  by_cases hlim : limit > maxLeaves
  · simp [hlim] at hbuild
  · simp only [hlim, ↓reduceIte] at hbuild
    generalize hsorted_eq : entries.qsort entryLt = sorted at hbuild
    by_cases hemp : sorted.isEmpty = true
    · simp [hemp] at hbuild
    · have hsne : 0 < sorted.size := by
        rw [Array.isEmpty_iff_size_eq_zero] at hemp
        omega
      simp only [hemp, Bool.false_eq_true, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.add_sub_cancel, Nat.div_one] at hbuild
      have hpw : sorted.toList.Pairwise (fun a b => entryLt b a = false) :=
        hsorted_eq ▸ Ix.CompileCert.Canon.qsort_pairwise entries entryLt entryLt_irrefl entryLt_trans
      let P : Nat → Array MarginEntry → Prop := fun k acc =>
        0 < acc.size ∧
        (∀ i (hi : i + 1 < acc.size), acc[i].address.cmpBytes acc[i + 1].address = .lt) ∧
        (∀ hne : 0 < acc.size, ∀ j (hj : k ≤ j) (hjs : j < sorted.size),
          (acc[acc.size - 1]'(by omega)).address = (sorted[j]'hjs).address ∨
          (acc[acc.size - 1]'(by omega)).address.cmpBytes (sorted[j]'hjs).address = .lt)
      cases hloop : forIn (m := Except String) (List.range' 1 (sorted.size - 1) 1) #[sorted[0]!]
          (fun i dedup =>
            if (sorted[i]!.address == dedup.back!.address) = true then
              if (dedup.back!.name.isNone && sorted[i]!.name.isSome) = true then
                Except.ok (ForInStep.yield (dedup.set! (dedup.size - 1) sorted[i]!))
              else
                Except.ok (ForInStep.yield dedup)
            else
              Except.ok (ForInStep.yield (dedup.push sorted[i]!))) with
      | error e => rw [hloop] at hbuild; cases hbuild
      | ok dedup =>
        rw [hloop] at hbuild
        have hinit : P 1 #[sorted[0]!] := by
          refine ⟨by simp, fun i hi => by simp at hi, fun _ j hj hjs => ?_⟩
          simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.sub_self,
            List.getElem_toArray, List.getElem_cons_zero, getElem!_pos sorted 0 hsne]
          rw [List.pairwise_iff_getElem] at hpw
          exact addr_not_gt_of_entryLt_false (hpw 0 j (by simp; omega) (by simp; omega) (by omega))
        have hdedup := forIn_except_inv (List.range' 1 (sorted.size - 1) 1) 1 #[sorted[0]!] dedup P _
          (fun i hi acc b' ⟨hne, hstrict, hback⟩ hy => by
            simp only [List.length_range'] at hi
            rw [List.getElem_range', Nat.one_mul] at hy
            have hks : 1 + i < sorted.size := by omega
            have hlast : acc.size - 1 < acc.size := by omega
            have hbk : acc.back! = acc[acc.size - 1]'hlast := by
              rw [Array.back!_eq_back?, Array.back?_eq_getElem?, getElem?_pos acc (acc.size - 1) hlast]
              rfl
            rw [getElem!_pos sorted (1 + i) hks, hbk] at hy
            by_cases hsame : (sorted[1 + i]'hks).address = (acc[acc.size - 1]'hlast).address
            · have hbt := (addr_beq_iff _ _).mpr hsame
              simp only [hbt, ↓reduceIte] at hy
              by_cases hrep : ((acc[acc.size - 1]'hlast).name.isNone && (sorted[1 + i]'hks).name.isSome) = true
              · simp only [hrep, ↓reduceIte, Except.ok.injEq, ForInStep.yield.injEq] at hy
                subst hy
                have hset : ∀ (q : Nat) (hq : q < acc.size),
                    (acc.set! (acc.size - 1) (sorted[1 + i]'hks))[q]'(by simp [hq]) =
                      if acc.size - 1 = q then sorted[1 + i]'hks else acc[q]'hq := by
                  intro q hq
                  change (acc.setIfInBounds (acc.size - 1) (sorted[1 + i]'hks))[q]'(by simp [hq]) = _
                  exact Array.getElem_setIfInBounds hq
                refine ⟨by simp [hne], ?_, ?_⟩
                · intro r hr
                  simp only [Array.size_set!] at hr
                  rw [hset r (by omega), hset (r + 1) hr]
                  have hr1 : acc.size - 1 ≠ r := by omega
                  simp only [hr1, ↓reduceIte]
                  by_cases hr2 : acc.size - 1 = r + 1
                  · simp only [hr2, ↓reduceIte, hsame]
                    have := hstrict r hr
                    simpa [hr2] using this
                  · simp only [hr2, ↓reduceIte]; exact hstrict r hr
                · intro _ j hj hjs
                  have hsz_eq : (acc.set! (acc.size - 1) (sorted[1 + i]'hks)).size = acc.size := by simp
                  simp only [hsz_eq, hset (acc.size - 1) hlast, ↓reduceIte, hsame]
                  exact hback hne j (by omega) hjs
              · simp only [hrep, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, ForInStep.yield.injEq] at hy
                subst hy
                exact ⟨hne, hstrict, fun _ j hj hjs => hback hne j (by omega) hjs⟩
            · have hbf := Bool.eq_false_iff.mpr fun h => hsame ((addr_beq_iff _ _).mp h)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, ForInStep.yield.injEq] at hy
              subst hy
              have hlt_cur : (acc[acc.size - 1]'hlast).address.cmpBytes (sorted[1 + i]'hks).address = .lt := by
                rcases hback hne (1 + i) (Nat.le_refl _) hks with heq | hlt
                · exact absurd heq.symm hsame
                · exact hlt
              refine ⟨by simp, ?_, ?_⟩
              · intro r hr
                simp only [Array.size_push] at hr
                by_cases hrl : r + 1 < acc.size
                · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hrl]
                  exact hstrict r hrl
                · have hreq : r = acc.size - 1 := by omega
                  have hr1 : r + 1 = acc.size := by omega
                  rw [Array.getElem_push_lt (by omega)]
                  simp only [hr1, Array.getElem_push_eq]
                  simpa [hreq] using hlt_cur
              · intro _ j hj hjs
                simp only [Array.size_push, Nat.add_sub_cancel, Array.getElem_push_eq]
                rw [List.pairwise_iff_getElem] at hpw
                exact addr_not_gt_of_entryLt_false (hpw (1 + i) j (by simp; omega) (by simp; omega) (by omega)))
          (fun _ _ _ _ _ hd => by
            split at hd
            · split at hd <;> cases hd
            · cases hd)
          hinit hloop
        by_cases hsz : dedup.size > limit
        · simp [hsz] at hbuild
        · simp only [hsz, ↓reduceIte] at hbuild
          cases hmr : merkleRootCanonical (dedup.map (·.address)) with
          | none => simp [hmr] at hbuild
          | some root =>
            simp only [hmr, Except.ok.injEq] at hbuild
            subst hbuild
            dsimp only
            exact ⟨hdedup.1, by omega, by omega, hmr, hdedup.2.1⟩

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = Except.ok r) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_throw_bind {ε α β : Type} {e : ε} {f : α → Except ε β} {r : β}
    (h : ((throw e : Except ε α) >>= f) = Except.ok r) : False := by
  cases h

private theorem except_if_throw {ε α β : Type} {p : Prop} [Decidable p] {e : ε}
    {f : α → Except ε β} {k : Except ε β} {r : β}
    (h : (if p then (throw e : Except ε α) >>= f else k) = Except.ok r) :
    ¬ p ∧ k = Except.ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact False.elim (except_throw_bind h)
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

/-- Every `MarginTable` accepted by `MarginTable.fromJson` has version 1,
    `1 ≤ entries.size ≤ maxLeaves`, commits to `merkleRootCanonical` of its
    entries, and is strictly sorted by `Address.cmpBytes`. -/
theorem fromJson_spec (j : Json) (t : MarginTable)
    (hparse : MarginTable.fromJson j = .ok t) :
    t.version = 1 ∧
    0 < t.entries.size ∧
    t.entries.size ≤ maxLeaves ∧
    merkleRootCanonical (t.entries.map (·.address)) = some t.root ∧
    ∀ i (hi : i + 1 < t.entries.size),
      t.entries[i].address.cmpBytes t.entries[i + 1].address = .lt := by
  unfold fromJson at hparse
  obtain ⟨version, -, hparse⟩ := except_bind_eq_ok hparse
  obtain ⟨hvne, hparse⟩ := except_if_throw hparse
  have hv1 : version = 1 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hvne; exact hvne
  obtain ⟨rootHex, -, hparse⟩ := except_bind_eq_ok hparse
  obtain ⟨root, -, hparse⟩ := except_bind_eq_ok hparse
  have hproof : ∃ proof? : Option Address,
      (do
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
        return { version, root, entries, proof := proof? }) = Except.ok t := by
    cases hp : j.getObjVal? "proof" with
    | error _ => rw [hp] at hparse; exact ⟨none, hparse⟩
    | ok jv =>
      rw [hp] at hparse
      cases jv with
      | null => exact ⟨none, hparse⟩
      | str s =>
        dsimp only at hparse
        obtain ⟨a, -, hf⟩ := except_bind_eq_ok hparse
        exact ⟨a, hf⟩
      | bool _ => exact False.elim (except_throw_bind hparse)
      | num _ => exact False.elim (except_throw_bind hparse)
      | arr _ => exact False.elim (except_throw_bind hparse)
      | obj _ => exact False.elim (except_throw_bind hparse)
  clear hparse
  obtain ⟨proof?, hparse⟩ := hproof
  obtain ⟨entriesJson, -, hparse⟩ := except_bind_eq_ok hparse
  obtain ⟨hemp, hparse⟩ := except_if_throw hparse
  obtain ⟨hbig, hparse⟩ := except_if_throw hparse
  have hejne : 0 < entriesJson.size := by
    rw [Array.isEmpty_iff_size_eq_zero] at hemp; omega
  obtain ⟨entries, hloop, hparse⟩ := except_bind_eq_ok hparse
  rw [← Array.forIn_toList, Array.toList_zipIdx] at hloop
  let P : Nat → Array MarginEntry → Prop := fun k acc =>
    acc.size = k ∧
    ∀ r (hr : r + 1 < acc.size), acc[r].address.cmpBytes acc[r + 1].address = .lt
  have hbody : ∀ (k : Nat) (ej : Json) (acc : Array MarginEntry) (st : ForInStep (Array MarginEntry)),
      P k acc →
      (do
        match ej.getObjVal? "index" with
        | .ok idxJson =>
          let idx ← idxJson.getNat?
          if idx != k then
            throw s!"margin table: entry {k} has index {idx}, expected {k}"
        | .error _ => pure ()
        let addrHex ← ej.getObjValAs? String "address"
        let addr ← requireAddrField s!"entries[{k}].address" addrHex
        let name? ← match ej.getObjVal? "name" with
          | .error _ => pure none
          | .ok Json.null => pure none
          | .ok (Json.str s) => pure (some s)
          | .ok _ => throw s!"margin table: entries[{k}].name must be a string"
        if k > 0 then
          let prev := acc[k - 1]!.address
          if Address.cmpBytes prev addr != .lt then
            throw s!"margin table: entries are not strictly sorted by address at index {k}"
        pure (ForInStep.yield (acc.push { address := addr, name := name? }))) = Except.ok st →
      ∃ b', st = .yield b' ∧ P (k + 1) b' := by
    intro k ej acc st ⟨hsz, hstrict⟩ hy
    have h1 : ∀ (u : Unit),
        (do
          let addrHex ← ej.getObjValAs? String "address"
          let addr ← requireAddrField s!"entries[{k}].address" addrHex
          let name? ← match ej.getObjVal? "name" with
            | .error _ => pure none
            | .ok Json.null => pure none
            | .ok (Json.str s) => pure (some s)
            | .ok _ => throw s!"margin table: entries[{k}].name must be a string"
          if k > 0 then
            let prev := acc[k - 1]!.address
            if Address.cmpBytes prev addr != .lt then
              throw s!"margin table: entries are not strictly sorted by address at index {k}"
          pure (ForInStep.yield (acc.push { address := addr, name := name? }))) = Except.ok st →
        ∃ b', st = .yield b' ∧ P (k + 1) b' := by
      intro _ hy
      obtain ⟨addrHex, -, hy⟩ := except_bind_eq_ok hy
      obtain ⟨addr, -, hy⟩ := except_bind_eq_ok hy
      have h2 : ∀ (name? : Option String),
          (do
            if k > 0 then
              let prev := acc[k - 1]!.address
              if Address.cmpBytes prev addr != .lt then
                throw s!"margin table: entries are not strictly sorted by address at index {k}"
            pure (ForInStep.yield (acc.push { address := addr, name := name? }))) =
            (Except.ok st : Except String (ForInStep (Array MarginEntry))) →
          ∃ b', st = .yield b' ∧ P (k + 1) b' := by
        intro name? hy
        by_cases hk0 : k > 0
        · simp only [hk0, ↓reduceIte] at hy
          obtain ⟨hcmp, hy⟩ := except_if_throw hy
          have hcmpf : (Address.cmpBytes acc[k - 1]!.address addr != .lt) = false :=
            Bool.eq_false_iff.mpr hcmp
          have hlt := (ord_bne_eq_false_iff _ _).mp hcmpf
          rw [getElem!_pos acc (k - 1) (by omega)] at hlt
          simp only [pure, Except.pure, Except.ok.injEq] at hy
          refine ⟨acc.push { address := addr, name := name? }, hy.symm, by simp [hsz], ?_⟩
          intro r hr
          simp only [Array.size_push] at hr
          by_cases hrl : r + 1 < acc.size
          · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hrl]
            exact hstrict r hrl
          · have hreq : r = k - 1 := by omega
            have hr1 : r + 1 = acc.size := by omega
            rw [Array.getElem_push_lt (by omega)]
            simp only [hr1, Array.getElem_push_eq]
            simpa [hreq] using hlt
        · simp only [hk0, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hy
          exact ⟨acc.push { address := addr, name := name? }, hy.symm, by simp [hsz],
            fun r hr => by simp only [Array.size_push] at hr; omega⟩
      cases hn : ej.getObjVal? "name" with
      | error _ => rw [hn] at hy; exact h2 none hy
      | ok jv =>
        rw [hn] at hy
        cases jv with
        | null => exact h2 none hy
        | str s => exact h2 (some s) hy
        | bool _ => exact False.elim (except_throw_bind hy)
        | num _ => exact False.elim (except_throw_bind hy)
        | arr _ => exact False.elim (except_throw_bind hy)
        | obj _ => exact False.elim (except_throw_bind hy)
    cases hi : ej.getObjVal? "index" with
    | error _ => rw [hi] at hy; exact h1 () hy
    | ok idxJson =>
      rw [hi] at hy
      dsimp only at hy
      obtain ⟨idx, -, hy⟩ := except_bind_eq_ok hy
      obtain ⟨-, hy⟩ := except_if_throw hy
      exact h1 () hy
  have hdone : P (0 + (entriesJson.toList.zipIdx 0).length) entries := by
    refine forIn_except_inv (entriesJson.toList.zipIdx 0) 0
      (Array.mkEmpty entriesJson.size) entries P _ ?_ ?_
      ⟨by simp, fun r hr => by simp at hr⟩ hloop
    · intro i _ acc b' hp hy
      rw [List.getElem_zipIdx, Nat.zero_add] at hy
      obtain ⟨b'', hst, hp'⟩ := hbody i _ acc (.yield b') (by simpa using hp) hy
      cases hst; simpa using hp'
    · intro i _ acc b' hp hd
      rw [List.getElem_zipIdx, Nat.zero_add] at hd
      obtain ⟨b'', hst, -⟩ := hbody i _ acc (.done b') (by simpa using hp) hd
      cases hst
  obtain ⟨hsz_e, hst_e⟩ := hdone
  simp only [Nat.zero_add, List.length_zipIdx, Array.length_toList] at hsz_e
  have hcount :
      (do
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
        return { version, root, entries, proof := proof? }) = Except.ok t := by
    cases hc : j.getObjVal? "count" with
    | error _ => rw [hc] at hparse; exact hparse
    | ok cj =>
      rw [hc] at hparse; dsimp only at hparse
      obtain ⟨c, -, hparse⟩ := except_bind_eq_ok hparse
      exact (except_if_throw hparse).2
  have hdepth :
      (do
        let some computedRoot := merkleRootCanonical (entries.map (·.address))
          | throw "margin table: failed to recompute canonical root"
        if computedRoot != root then
          throw s!"margin table: root mismatch (declared {root}, computed {computedRoot})"
        return { version, root, entries, proof := proof? }) =
      (Except.ok t : Except String MarginTable) := by
    cases hd : j.getObjVal? "depth" with
    | error _ => rw [hd] at hcount; exact hcount
    | ok dj =>
      rw [hd] at hcount; dsimp only at hcount
      obtain ⟨d, -, hcount⟩ := except_bind_eq_ok hcount
      exact (except_if_throw hcount).2
  cases hmr : merkleRootCanonical (entries.map (·.address)) with
  | none =>
    simp only [hmr, throw, throwThe_except] at hdepth
    cases hdepth
  | some computedRoot =>
    simp only [hmr] at hdepth
    obtain ⟨hrc, hdepth⟩ := except_if_throw hdepth
    have hreq : computedRoot = root := by
      have : (computedRoot != root) = false := Bool.eq_false_iff.mpr hrc
      have hb : (computedRoot == root) = true := by
        unfold bne at this
        cases h : computedRoot == root
        · rw [h] at this; cases this
        · rfl
      exact (addr_beq_iff _ _).mp hb
    simp only [pure, Except.pure, Except.ok.injEq] at hdepth
    subst hreq
    subst hdepth
    dsimp only
    exact ⟨hv1, by omega, by omega, hmr, hst_e⟩

/-- Every proof returned by `MarginTable.prove` self-verifies against `t.root`
    and indexes an entry of `t` whose address equals `target`. -/
theorem prove_sound (t : MarginTable) (target : Address) (p : MarginProof)
    (hprove : t.prove target = .ok p) :
    MarginProof.verify t.root target p = true ∧
    p.siblings.size ≤ maxDepth ∧
    p.index.toNat < t.entries.size ∧
    t.entries.size ≤ maxLeaves ∧
    t.entries[p.index.toNat]?.map (·.address) = some target := by
  unfold prove at hprove
  simp only [bind, Except.bind, pure, Except.pure,
    throw, throwThe_except] at hprove
  by_cases hbig : t.entries.size > maxLeaves
  · simp [hbig] at hprove
  · simp only [hbig, ↓reduceIte] at hprove
    cases hfi : (t.entries.map (·.address)).findIdx? (· == target) with
    | none => simp [hfi] at hprove
    | some idx =>
      simp only [hfi] at hprove
      cases hmp : merkleProofCanonical (t.entries.map (·.address)) target with
      | none => simp [hmp] at hprove
      | some path =>
        simp only [hmp] at hprove
        by_cases hd : path.size > maxDepth
        · simp [hd] at hprove
        · by_cases hi : idx ≥ 2 ^ path.size
          · simp [hd, hi] at hprove
          · simp only [hd, hi, ↓reduceIte] at hprove
            cases hv : MarginProof.verify t.root target { index := idx.toUInt8, siblings := path.map (·.1) } with
            | false => simp [hv] at hprove
            | true =>
              simp only [hv, ↓reduceIte, Except.ok.injEq] at hprove
              subst hprove
              have ⟨hlt, hget, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
              have hlt_e : idx < t.entries.size := by simpa using hlt
              have hu8 : idx.toUInt8.toNat = idx := by
                unfold maxLeaves at hbig
                exact UInt8.toNat_ofNat_of_lt (by show idx < UInt8.size; simp [UInt8.size]; omega)
              have haddr : (t.entries[idx]'hlt_e).address = target := by
                rw [Array.getElem_map] at hget
                exact (addr_beq_iff _ _).mp hget
              refine ⟨hv, by simp; omega, by simp [hu8, hlt_e], by omega, ?_⟩
              simp [hu8, hlt_e, haddr]

/-- Every proof returned by `MarginTable.proveEmbedded` self-verifies against
    `t.root`, embeds `target`, satisfies `siblings.size ≤ maxEmbeddedDepth`, and
    indexes an entry of `t` whose address equals `target`. -/
theorem proveEmbedded_sound (t : MarginTable) (target : Address) (p : MarginEmbeddedProof)
    (hprove : t.proveEmbedded target = .ok p) :
    MarginEmbeddedProof.verify t.root p = true ∧
    p.leaf = target ∧
    p.siblings.size ≤ maxEmbeddedDepth ∧
    p.index.toNat < t.entries.size ∧
    t.entries.size ≤ maxEmbeddedLeaves ∧
    t.entries[p.index.toNat]?.map (·.address) = some target := by
  unfold proveEmbedded at hprove
  simp only [bind, Except.bind, pure, Except.pure,
    throw, throwThe_except] at hprove
  by_cases hbig : t.entries.size > maxEmbeddedLeaves
  · simp [hbig] at hprove
  · simp only [hbig, ↓reduceIte] at hprove
    cases hbase : t.prove target with
    | error _ => simp [hbase] at hprove
    | ok base =>
      simp only [hbase] at hprove
      by_cases hd : base.siblings.size > maxEmbeddedDepth
      · simp [hd] at hprove
      · simp only [hd, ↓reduceIte] at hprove
        cases hv : MarginEmbeddedProof.verify t.root
            { index := base.index, leaf := target, siblings := base.siblings } with
        | false => simp [hv] at hprove
        | true =>
          simp only [hv, ↓reduceIte, Except.ok.injEq] at hprove
          subst hprove
          obtain ⟨_, _, hi, _, hget⟩ := prove_sound t target base hbase
          dsimp only
          exact ⟨hv, rfl, by omega, hi, by omega, hget⟩

/-- Soundness of `MarginProof.verify` against any `MarginTable` produced by `MarginTable.build`. -/
theorem verify_of_build (entries : Array MarginEntry) (proof? : Option Address) (limit : Nat)
    (t : MarginTable) (leaf : Address) (p : MarginProof)
    (hbuild : MarginTable.build entries proof? limit = .ok t)
    (hver : MarginProof.verify t.root leaf p = true) :
    match extractCanonicalBreak (t.entries.map (·.address)) leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some leaf ∧ p.siblings.size = t.depth
    | some hb => hb.Valid := by
  obtain ⟨_, _, hmax, hroot, hsorted⟩ := build_spec entries proof? limit t hbuild
  have h := MarginProof.verify_merkleRootCanonical (t.entries.map (·.address)) t.root leaf p
    (fun i hi => by
      simp only [Array.size_map] at hi
      simpa using hsorted i hi)
    (by unfold maxLeaves at hmax; simp; omega)
    hroot hver
  simpa [depth, Array.getElem?_map] using h

/-- Collision-only soundness of `MarginProof.verify` against `MarginTable.build`
    at exact table depth and in-range index. -/
theorem verify_of_build_collision (entries : Array MarginEntry) (proof? : Option Address)
    (limit : Nat) (t : MarginTable) (leaf : Address) (p : MarginProof)
    (hbuild : MarginTable.build entries proof? limit = .ok t)
    (hdepth : p.siblings.size = t.depth)
    (hidx : p.index.toNat < t.entries.size)
    (hver : MarginProof.verify t.root leaf p = true) :
    match extractCanonicalCollision (t.entries.map (·.address)) leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some leaf
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  obtain ⟨_, _, hmax, hroot, hsorted⟩ := build_spec entries proof? limit t hbuild
  have h := MarginProof.verify_sound (t.entries.map (·.address)) t.root leaf p
    (fun i hi => by
      simp only [Array.size_map] at hi
      simpa using hsorted i hi)
    (by unfold maxLeaves at hmax; simp; omega)
    hroot (by simpa [depth] using hdepth) (by simpa using hidx) hver
  simpa [Array.getElem?_map] using h

/-- Soundness of `MarginProof.verify` against any `MarginTable` accepted by `MarginTable.fromJson`. -/
theorem verify_of_fromJson (j : Json) (t : MarginTable) (leaf : Address) (p : MarginProof)
    (hparse : MarginTable.fromJson j = .ok t)
    (hver : MarginProof.verify t.root leaf p = true) :
    match extractCanonicalBreak (t.entries.map (·.address)) leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some leaf ∧ p.siblings.size = t.depth
    | some hb => hb.Valid := by
  obtain ⟨_, _, hmax, hroot, hsorted⟩ := fromJson_spec j t hparse
  have h := MarginProof.verify_merkleRootCanonical (t.entries.map (·.address)) t.root leaf p
    (fun i hi => by
      simp only [Array.size_map] at hi
      simpa using hsorted i hi)
    (by unfold maxLeaves at hmax; simp; omega)
    hroot hver
  simpa [depth, Array.getElem?_map] using h

/-- Collision-only soundness of `MarginProof.verify` against `MarginTable.fromJson`
    at exact table depth and in-range index. -/
theorem verify_of_fromJson_collision (j : Json) (t : MarginTable) (leaf : Address)
    (p : MarginProof)
    (hparse : MarginTable.fromJson j = .ok t)
    (hdepth : p.siblings.size = t.depth)
    (hidx : p.index.toNat < t.entries.size)
    (hver : MarginProof.verify t.root leaf p = true) :
    match extractCanonicalCollision (t.entries.map (·.address)) leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some leaf
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  obtain ⟨_, _, hmax, hroot, hsorted⟩ := fromJson_spec j t hparse
  have h := MarginProof.verify_sound (t.entries.map (·.address)) t.root leaf p
    (fun i hi => by
      simp only [Array.size_map] at hi
      simpa using hsorted i hi)
    (by unfold maxLeaves at hmax; simp; omega)
    hroot (by simpa [depth] using hdepth) (by simpa using hidx) hver
  simpa [Array.getElem?_map] using h

/-- Soundness of `MarginEmbeddedProof.verify` against `MarginTable.build`. -/
theorem verifyEmbedded_of_build (entries : Array MarginEntry) (proof? : Option Address)
    (limit : Nat) (t : MarginTable) (p : MarginEmbeddedProof)
    (hbuild : MarginTable.build entries proof? limit = .ok t)
    (hver : MarginEmbeddedProof.verify t.root p = true) :
    match extractCanonicalBreak (t.entries.map (·.address)) p.leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some p.leaf ∧ p.siblings.size = t.depth
    | some hb => hb.Valid := by
  have hmp := ((MarginEmbeddedProof.verify_iff t.root p).mp hver).2
  simpa [MarginEmbeddedProof.toMerklePath_eq] using
    verify_of_build entries proof? limit t p.leaf
      { index := p.index, siblings := p.siblings } hbuild hmp

/-- Soundness of `MarginEmbeddedProof.verify` against `MarginTable.fromJson`. -/
theorem verifyEmbedded_of_fromJson (j : Json) (t : MarginTable) (p : MarginEmbeddedProof)
    (hparse : MarginTable.fromJson j = .ok t)
    (hver : MarginEmbeddedProof.verify t.root p = true) :
    match extractCanonicalBreak (t.entries.map (·.address)) p.leaf p.toMerklePath with
    | none => t.entries[p.index.toNat]?.map (·.address) = some p.leaf ∧ p.siblings.size = t.depth
    | some hb => hb.Valid := by
  have hmp := ((MarginEmbeddedProof.verify_iff t.root p).mp hver).2
  simpa [MarginEmbeddedProof.toMerklePath_eq] using
    verify_of_fromJson j t p.leaf
      { index := p.index, siblings := p.siblings } hparse hmp

end MarginTable

/-! ### Non-vacuity witnesses (1-, 2-, and 3-leaf round-trips, pure Lean) -/

/-- Universal 1-leaf round-trip and non-vacuity for `MarginTable.prove`,
    `MarginTable.proveEmbedded`, `MarginProof.verify`, and `MarginEmbeddedProof.verify`. -/
theorem nonVacuity_one_leaf (a : Address) :
    let t : MarginTable := { root := leafHash a, entries := #[{ address := a }] }
    let p : MarginProof := { index := 0, siblings := #[] }
    let pe : MarginEmbeddedProof := { index := 0, leaf := a, siblings := #[] }
    merkleRootCanonical #[a] = some t.root ∧
    t.prove a = .ok p ∧
    t.proveEmbedded a = .ok pe ∧
    MarginProof.verify t.root a p = true ∧
    MarginEmbeddedProof.verify t.root pe = true := by
  dsimp only
  have hroot := merkleRootCanonical_singleton a
  have hmp : MarginProof.verify (leafHash a) a { index := 0, siblings := #[] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    have : ({ index := 0, siblings := #[] } : MarginProof).toMerklePath = #[] := by
      simp [MarginProof.toMerklePath]
    rw [this, evalMerklePath_empty]
  have hmpe : MarginEmbeddedProof.verify (leafHash a) { index := 0, leaf := a, siblings := #[] } = true := by
    rw [MarginEmbeddedProof.verify_iff]
    exact ⟨by simp [maxEmbeddedDepth], hmp⟩
  have hmap : (#[{ address := a }] : Array MarginEntry).map (·.address) = #[a] := by
    apply Array.ext
    · simp
    · intro i hi _
      have : i = 0 := by simp at hi; omega
      subst this; simp
  have hp : MarginTable.prove { root := leafHash a, entries := #[{ address := a }] } a =
      .ok { index := 0, siblings := #[] } := by
    unfold MarginTable.prove
    simp only [hmap, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
      maxLeaves, show ¬ (1 > 256) by omega, ↓reduceIte,
      Array.findIdx?, Array.findIdx?.loop, Nat.zero_lt_one, ↓reduceDIte,
      List.getElem_toArray, List.getElem_cons_zero, (addr_beq_iff a a).mpr rfl,
      merkleProofCanonical_singleton, maxDepth, show ¬ (0 > 8) by omega,
      Nat.pow_zero, ge_iff_le, show ¬ (1 ≤ 0) by omega,
      show (0 : Nat).toUInt8 = 0 from rfl, Array.map_empty,
      hmp, pure, Except.pure]
  have hpe : MarginTable.proveEmbedded { root := leafHash a, entries := #[{ address := a }] } a =
      .ok { index := 0, leaf := a, siblings := #[] } := by
    unfold MarginTable.proveEmbedded
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
      maxEmbeddedLeaves, show ¬ (1 > 128) by omega, ↓reduceIte,
      hp, maxEmbeddedDepth, show ¬ (0 > 7) by omega,
      hmpe, pure, Except.pure, bind, Except.bind]
  exact ⟨hroot, hp, hpe, hmp, hmpe⟩

/-- Universal 2-leaf round-trip and non-vacuity for strictly ordered `a < b`. -/
theorem nonVacuity_two_leaves (a b : Address) (hlt : a.cmpBytes b = .lt) :
    let t : MarginTable :=
      { root := nodeHash (leafHash a) (leafHash b)
      , entries := #[{ address := a }, { address := b }] }
    let p₀ : MarginProof := { index := 0, siblings := #[leafHash b] }
    let p₁ : MarginProof := { index := 1, siblings := #[leafHash a] }
    let pe₀ : MarginEmbeddedProof := { index := 0, leaf := a, siblings := #[leafHash b] }
    let pe₁ : MarginEmbeddedProof := { index := 1, leaf := b, siblings := #[leafHash a] }
    merkleRootCanonical #[a, b] = some t.root ∧
    t.prove a = .ok p₀ ∧
    t.prove b = .ok p₁ ∧
    t.proveEmbedded a = .ok pe₀ ∧
    t.proveEmbedded b = .ok pe₁ ∧
    MarginProof.verify t.root a p₀ = true ∧
    MarginProof.verify t.root b p₁ = true ∧
    MarginEmbeddedProof.verify t.root pe₀ = true ∧
    MarginEmbeddedProof.verify t.root pe₁ = true := by
  dsimp only
  have hne : a ≠ b := fun h => by subst h; rw [cmpBytes_self] at hlt; cases hlt
  have hneq : (a == b) = false := Bool.eq_false_iff.mpr fun h => hne ((addr_beq_iff a b).mp h)
  have hroot := merkleRootCanonical_pair a b hlt
  have htp0 : ({ index := 0, siblings := #[leafHash b] } : MarginProof).toMerklePath =
      #[(leafHash b, false)] := by
    apply Array.ext
    · simp [MarginProof.toMerklePath]
    · intro i hi _
      have : i = 0 := by simp [MarginProof.toMerklePath] at hi; omega
      subst this; simp [MarginProof.toMerklePath]
  have htp1 : ({ index := 1, siblings := #[leafHash a] } : MarginProof).toMerklePath =
      #[(leafHash a, true)] := by
    apply Array.ext
    · simp [MarginProof.toMerklePath]
    · intro i hi _
      have : i = 0 := by simp [MarginProof.toMerklePath] at hi; omega
      subst this; simp [MarginProof.toMerklePath]
  have hmp0 : MarginProof.verify (nodeHash (leafHash a) (leafHash b)) a
      { index := 0, siblings := #[leafHash b] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    rw [htp0, show (#[(leafHash b, false)] : MerklePath) = (#[] : MerklePath).push (leafHash b, false) from rfl,
      evalMerklePath_push, evalMerklePath_empty]
    simp
  have hmp1 : MarginProof.verify (nodeHash (leafHash a) (leafHash b)) b
      { index := 1, siblings := #[leafHash a] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    rw [htp1, show (#[(leafHash a, true)] : MerklePath) = (#[] : MerklePath).push (leafHash a, true) from rfl,
      evalMerklePath_push, evalMerklePath_empty]
    simp
  have hmpe0 : MarginEmbeddedProof.verify (nodeHash (leafHash a) (leafHash b))
      { index := 0, leaf := a, siblings := #[leafHash b] } = true := by
    rw [MarginEmbeddedProof.verify_iff]; exact ⟨by simp [maxEmbeddedDepth], hmp0⟩
  have hmpe1 : MarginEmbeddedProof.verify (nodeHash (leafHash a) (leafHash b))
      { index := 1, leaf := b, siblings := #[leafHash a] } = true := by
    rw [MarginEmbeddedProof.verify_iff]; exact ⟨by simp [maxEmbeddedDepth], hmp1⟩
  have hmap : (#[{ address := a }, { address := b }] : Array MarginEntry).map (·.address) = #[a, b] := by
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with | 0 => simp | 1 => simp
  have hmf0 : (#[(leafHash b, false)] : MerklePath).map (·.1) = #[leafHash b] := by
    apply Array.ext
    · simp
    · intro i hi _; match i with | 0 => simp
  have hmf1 : (#[(leafHash a, true)] : MerklePath).map (·.1) = #[leafHash a] := by
    apply Array.ext
    · simp
    · intro i hi _; match i with | 0 => simp
  have hp0 : MarginTable.prove
      { root := nodeHash (leafHash a) (leafHash b)
      , entries := #[{ address := a }, { address := b }] } a =
      .ok { index := 0, siblings := #[leafHash b] } := by
    unfold MarginTable.prove
    simp only [hmap, List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
      maxLeaves, show ¬ (2 > 256) by omega, ↓reduceIte,
      Array.findIdx?, Array.findIdx?.loop, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_toArray, List.getElem_cons_zero, (addr_beq_iff a a).mpr rfl,
      merkleProofCanonical_pair_left a b hlt, maxDepth, show ¬ (1 > 8) by omega,
      Nat.pow_one, ge_iff_le, show ¬ (2 ≤ 0) by omega,
      show (0 : Nat).toUInt8 = 0 from rfl, hmf0,
      hmp0, pure, Except.pure]
  have hp1 : MarginTable.prove
      { root := nodeHash (leafHash a) (leafHash b)
      , entries := #[{ address := a }, { address := b }] } b =
      .ok { index := 1, siblings := #[leafHash a] } := by
    unfold MarginTable.prove
    simp only [hmap, List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
      maxLeaves, show ¬ (2 > 256) by omega, ↓reduceIte,
      Array.findIdx?, Array.findIdx?.loop, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_toArray, List.getElem_cons_zero, hneq, Bool.false_eq_true,
      Nat.zero_add, Nat.lt_add_one, List.getElem_cons_succ, (addr_beq_iff b b).mpr rfl,
      merkleProofCanonical_pair_right a b hlt hne, maxDepth, show ¬ (1 > 8) by omega,
      Nat.pow_one, ge_iff_le, show ¬ (2 ≤ 1) by omega,
      show (1 : Nat).toUInt8 = 1 from rfl, hmf1,
      hmp1, pure, Except.pure]
  have hpe0 : MarginTable.proveEmbedded
      { root := nodeHash (leafHash a) (leafHash b)
      , entries := #[{ address := a }, { address := b }] } a =
      .ok { index := 0, leaf := a, siblings := #[leafHash b] } := by
    unfold MarginTable.proveEmbedded
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
      maxEmbeddedLeaves, show ¬ (2 > 128) by omega, ↓reduceIte,
      hp0, maxEmbeddedDepth, show ¬ (1 > 7) by omega,
      hmpe0, pure, Except.pure, bind, Except.bind]
  have hpe1 : MarginTable.proveEmbedded
      { root := nodeHash (leafHash a) (leafHash b)
      , entries := #[{ address := a }, { address := b }] } b =
      .ok { index := 1, leaf := b, siblings := #[leafHash a] } := by
    unfold MarginTable.proveEmbedded
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
      maxEmbeddedLeaves, show ¬ (2 > 128) by omega, ↓reduceIte,
      hp1, maxEmbeddedDepth, show ¬ (1 > 7) by omega,
      hmpe1, pure, Except.pure, bind, Except.bind]
  exact ⟨hroot, hp0, hp1, hpe0, hpe1, hmp0, hmp1, hmpe0, hmpe1⟩

/-- Universal 3-leaf (odd-padded) non-vacuity witness for `MarginProof.verify`
    and `MarginEmbeddedProof.verify` against `merkleRootCanonical`. -/
theorem nonVacuity_three_leaves (a b c : Address)
    (hab : a.cmpBytes b = .lt) (hbc : b.cmpBytes c = .lt) :
    let r := nodeHash (nodeHash (leafHash a) (leafHash b)) (nodeHash (leafHash c) zeroAddress)
    merkleRootCanonical #[a, b, c] = some r ∧
    MarginProof.verify r a { index := 0, siblings := #[leafHash b, nodeHash (leafHash c) zeroAddress] } = true ∧
    MarginProof.verify r b { index := 1, siblings := #[leafHash a, nodeHash (leafHash c) zeroAddress] } = true ∧
    MarginProof.verify r c { index := 2, siblings := #[zeroAddress, nodeHash (leafHash a) (leafHash b)] } = true ∧
    MarginEmbeddedProof.verify r { index := 2, leaf := c, siblings := #[zeroAddress, nodeHash (leafHash a) (leafHash b)] } = true := by
  dsimp only
  have htp : ∀ (idx : UInt8) (s₀ s₁ : Address) (b₀ b₁ : Bool),
      (((idx.toNat >>> 0) &&& 1) == 1) = b₀ →
      (((idx.toNat >>> 1) &&& 1) == 1) = b₁ →
      ({ index := idx, siblings := #[s₀, s₁] } : MarginProof).toMerklePath =
        ((#[] : MerklePath).push (s₀, b₀)).push (s₁, b₁) := by
    intro idx s₀ s₁ b₀ b₁ hb0 hb1
    apply Array.ext
    · simp [MarginProof.toMerklePath]
    · intro i hi _
      simp only [MarginProof.toMerklePath, Array.size_map, Array.size_zipIdx,
        List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => simp only [Nat.shiftRight_zero, Nat.and_one_is_mod] at hb0; simp [MarginProof.toMerklePath, hb0]
      | 1 => simp only [Nat.and_one_is_mod] at hb1; simp [MarginProof.toMerklePath, hb1]
  let r := nodeHash (nodeHash (leafHash a) (leafHash b)) (nodeHash (leafHash c) zeroAddress)
  have h0 : MarginProof.verify r a
      { index := 0, siblings := #[leafHash b, nodeHash (leafHash c) zeroAddress] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    rw [htp 0 _ _ false false (by decide) (by decide),
      evalMerklePath_push, evalMerklePath_push, evalMerklePath_empty]
    simp [r]
  have h1 : MarginProof.verify r b
      { index := 1, siblings := #[leafHash a, nodeHash (leafHash c) zeroAddress] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    rw [htp 1 _ _ true false (by decide) (by decide),
      evalMerklePath_push, evalMerklePath_push, evalMerklePath_empty]
    simp [r]
  have h2 : MarginProof.verify r c
      { index := 2, siblings := #[zeroAddress, nodeHash (leafHash a) (leafHash b)] } = true := by
    rw [MarginProof.verify_iff_eval]
    refine ⟨by simp [maxDepth], by simp, ?_⟩
    rw [htp 2 _ _ false true (by decide) (by decide),
      evalMerklePath_push, evalMerklePath_push, evalMerklePath_empty]
    simp [r]
  have he2 : MarginEmbeddedProof.verify r
      { index := 2, leaf := c, siblings := #[zeroAddress, nodeHash (leafHash a) (leafHash b)] } = true := by
    rw [MarginEmbeddedProof.verify_iff]; exact ⟨by simp [maxEmbeddedDepth], h2⟩
  exact ⟨merkleRootCanonical_triple a b c hab hbc, h0, h1, h2, he2⟩

/-- Concrete witness that strictly ordered 64-byte addresses exist, discharging
    the ordering premises of `nonVacuity_two_leaves` and `nonVacuity_three_leaves`. -/
theorem nonVacuity_ordered_addresses :
    let a : Address := ⟨⟨Array.replicate 64 0⟩⟩
    let b : Address := ⟨⟨Array.replicate 64 1⟩⟩
    let c : Address := ⟨⟨Array.replicate 64 2⟩⟩
    a.cmpBytes b = .lt ∧ b.cmpBytes c = .lt := by
  dsimp only
  rw [cmpBytes_eq_compare, cmpBytes_eq_compare]
  decide

end Ix.Margin

end
