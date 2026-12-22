/-
  # Merkle: canonical and free-form Merkle trees over `Address` leaves

  Two construction modes share the same hash primitives:

  - **Canonical** (`merkleRootCanonical`): lex-sorted, deduped leaves;
    odd levels padded with a zero sentinel. Used for env merkle roots
    (deterministic env identity) and as the default builder for
    assumption-tree roots.
  - **Free-form** (`merkleJoin`): O(1) composition of two existing
    subtree roots into a new root. Used to aggregate the assumption
    sets of two claims without re-sorting all leaves.

  ## Domain separation

  Leaves are hashed as `blake3(0x00 || addr)` and internal nodes as
  `blake3(0x01 || left || right)`. Follows RFC 6962 (Certificate
  Transparency) convention. Strictly speaking the prefix bytes are
  redundant for our scheme because leaf inputs (32 B) and node inputs
  (64 B) have distinct lengths — so cross-length Blake3 collision is
  the only attack vector and that's infeasible. But the prefix bytes
  make the security argument structural rather than parametric, robust
  under future refactors (variable-length leaves, raw-address mixing)
  and hash swaps (Poseidon2 sponge has fixed arity and doesn't give
  the length argument for free).

  ## Odd-leaf padding

  The canonical builder pads odd levels with a fixed `[0u8; 32]`
  sentinel rather than duplicating the trailing leaf. Duplication
  introduces CVE-2012-2459-style malleability where two distinct leaf
  lists can produce the same root.
-/

module
public import Ix.Address
public import Ix.Crypto.Blake2b512
import all Ix.Address
import all IxCK.Address.Core
import all Ix.Common
import Init.Data.ByteArray.Lemmas
import Init.Data.Range.Lemmas

public section

namespace Ix.Merkle

/-- Domain-separation prefix for leaf hashes. -/
def LEAF_DOMAIN : UInt8 := 0x00

/-- Domain-separation prefix for internal-node hashes. -/
def NODE_DOMAIN : UInt8 := 0x01

/-- 32-byte zero sentinel used as canonical-tree padding. -/
def ZERO_SENTINEL : ByteArray := ⟨Array.replicate 32 0⟩

/-- The fixed zero-sentinel address. -/
def zeroAddress : Address := ⟨ZERO_SENTINEL⟩

/-- Hash a leaf value into its canonical leaf-level digest. -/
def leafHash (addr : Address) : Address :=
  Address.blake3 (⟨#[LEAF_DOMAIN]⟩ ++ addr.hash)

/-- Hash a pair of child digests into their parent internal-node digest. -/
def nodeHash (left right : Address) : Address :=
  Address.blake3 (⟨#[NODE_DOMAIN]⟩ ++ left.hash ++ right.hash)

/--
Combine two existing subtree roots into a new free-form root in O(1).

The result is a non-canonical tree even if both inputs were canonical;
verifiers accept both forms and recover the leaf set by walking the
tree from witness data.
-/
@[inline] def merkleJoin (left right : Address) : Address :=
  nodeHash left right

/-! ## Helpers -/

/-- Check whether an Array of Addresses is already strictly ascending under
`Address.cmpBytes` (and therefore sorted and duplicate-free). -/
private def isStrictlySortedAddrs (xs : Array Address) : Bool := Id.run do
  for i in [1:xs.size] do
    if xs[i - 1]!.cmpBytes xs[i]! != .lt then
      return false
  return true

/-- Sort an Array of Addresses lex-ascending by hash bytes. `Address.cmpBytes`
is the order of `Ord Address` without building byte lists per comparison. -/
private def sortAddrs (xs : Array Address) : Array Address :=
  xs.qsort fun a b => a.cmpBytes b == .lt

/-- Deduplicate a sorted Array of Addresses. -/
private def dedupSortedAddrs (xs : Array Address) : Array Address := Id.run do
  if xs.isEmpty then return #[]
  let mut result : Array Address := (Array.emptyWithCapacity xs.size).push xs[0]!
  for i in [1:xs.size] do
    if !(xs[i]! == xs[i-1]!) then
      result := result.push xs[i]!
  return result

/-- One level of the canonical tree: pair adjacent siblings, pad with
zero sentinel if odd count. -/
private def reduceLevel (level : Array Address) : Array Address :=
  Array.ofFn (n := (level.size + 1) / 2) fun ⟨k, hk⟩ =>
    let l := level[2 * k]'(by omega)
    let r := if h : 2 * k + 1 < level.size then level[2 * k + 1]'h else zeroAddress
    nodeHash l r

/-- Hash a contiguous slice `sorted[lo:hi]` (with `1 ≤ hi - lo ≤ 1024`) into leaf
digests and reduce through 10 canonical tree levels to a single level-10 digest. -/
private def reduceChunk10 (sorted : Array Address) (lo hi : Nat) : Address := Id.run do
  let mut level : Array Address := Array.emptyWithCapacity (hi - lo)
  for i in [lo:hi] do
    level := level.push (leafHash sorted[i]!)
  for _ in [:10] do
    level := reduceLevel level
  return level[0]!

/-- Reduce a list of nodes to a single root via repeated `reduceLevel`.
Assumes input is non-empty. -/
private def buildTree (level : Array Address) : Address :=
  if _ : level.size ≤ 1 then level[0]!
  else buildTree (reduceLevel level)
termination_by level.size
decreasing_by
  simp [reduceLevel]
  omega

/-- Build the canonical merkle root over a leaf set. Leaves are
lex-sorted and deduplicated before hashing. Returns:

- `none` if `leaves` is empty (post-dedup).
- `some (leafHash x)` for a single leaf.
- otherwise an internal-node root with odd levels padded by
  `zeroAddress`.
-/
def merkleRootCanonical (leaves : Array Address) : Option Address :=
  let sorted := if isStrictlySortedAddrs leaves then leaves else dedupSortedAddrs (sortAddrs leaves)
  if sorted.isEmpty then
    none
  else if sorted.size == 1 then
    some (leafHash sorted[0]!)
  else if sorted.size ≤ 512 then
    some (buildTree (sorted.map leafHash))
  else
    let numChunks := (sorted.size + 1023) / 1024
    let tasks := (Array.range numChunks).map fun c =>
      let lo := c * 1024
      let hi := Nat.min (lo + 1024) sorted.size
      Task.spawn fun _ => reduceChunk10 sorted lo hi
    some (buildTree (tasks.map (·.get)))

/-! ## Membership proofs -/

/-- A merkle-path step: `(sibling, isLeft)`. `isLeft = true` means the
sibling sits on the left side at this level, so verification combines
it as `nodeHash sibling current`; otherwise `nodeHash current sibling`. -/
abbrev MerklePath := Array (Address × Bool)

/-- One step of the canonical proof generator: record the sibling at
position `pos` in `level`, then return the next level and updated
position. -/
private def proofStep (level : Array Address) (pos : Nat)
    : (Array Address × Address × Bool × Nat) :=
  let z := zeroAddress
  let siblingIdx := pos ^^^ 1
  let sibling := if h : siblingIdx < level.size then level[siblingIdx] else z
  let isLeft := pos % 2 == 1
  let next := reduceLevel level
  (next, sibling, isLeft, pos / 2)

/-- Produce a sibling-path for `target` in the canonical tree over
`leaves`. Returns `none` if `target` is not in the (post-dedup) leaf
set. Returns the empty path for a single-leaf tree. -/
def merkleProofCanonical (leaves : Array Address) (target : Address)
    : Option MerklePath :=
  let sorted := if isStrictlySortedAddrs leaves then leaves else dedupSortedAddrs (sortAddrs leaves)
  if sorted.isEmpty then
    none
  else
    -- Linear find — assumption sets are small in v1.
    let idxOpt := sorted.findIdx? (fun a => a == target)
    match idxOpt with
    | none => none
    | some idx =>
      if sorted.size == 1 then
        some #[]
      else
        some (go (sorted.map leafHash) idx #[])
  where
    go (level : Array Address) (pos : Nat) (acc : MerklePath) : MerklePath :=
      if _ : level.size ≤ 1 then acc
      else
        let step := proofStep level pos
        go step.1 step.2.2.2 (acc.push (step.2.1, step.2.2.1))
    termination_by level.size
    decreasing_by
      simp [proofStep, reduceLevel]
      omega

/-- Verify a merkle membership proof against any root (canonical or
free-form). Shape-agnostic — verification just hashes upward. -/
def verifyMerkleProof (root : Address) (leaf : Address)
    (path : MerklePath) : Bool :=
  let final := path.foldl
    (fun current (sibling, isLeft) =>
      if isLeft then nodeHash sibling current else nodeHash current sibling)
    (leafHash leaf)
  final == root

/-! ## Soundness and canonical-tree lemmas -/

/-- Exact canonical Merkle tree depth (number of pairing rounds) for `n` leaves (`n ≥ 1`). -/
def canonicalDepth (n : Nat) : Nat :=
  if _ : n ≤ 1 then 0 else canonicalDepth ((n + 1) / 2) + 1
termination_by n
decreasing_by omega

/-- Fold a `MerklePath` upward from a starting digest `cur`, matching `verifyMerkleProof`. -/
def evalMerklePath (cur : Address) (path : MerklePath) : Address :=
  path.foldl
    (fun current (sibling, isLeft) =>
      if isLeft then nodeHash sibling current else nodeHash current sibling)
    cur

/-- Decode the 0-based leaf index from a `MerklePath`'s `isLeft` bits (level 0 is bit 0). -/
def pathIndex (path : MerklePath) : Nat :=
  path.foldr (fun (_, isLeft) acc => 2 * acc + if isLeft then 1 else 0) 0

/-- Concrete witness of a `Address.blake3` collision or zero-sentinel preimage. -/
inductive HashBreak where
  /-- Two distinct byte strings sharing the same `Address.blake3` digest. -/
  | collision (a b : ByteArray)
  /-- A byte string whose `Address.blake3` digest equals `zeroAddress`. -/
  | zeroPreimage (pre : ByteArray)
  deriving BEq, Repr, Inhabited

/-- Validity of a `HashBreak` witness against the executed `Address.blake3`. -/
@[expose] def HashBreak.Valid : HashBreak → Prop
  | .collision a b => a ≠ b ∧ Address.blake3 a = Address.blake3 b
  | .zeroPreimage pre => Address.blake3 pre = zeroAddress

private def leafPreimage (addr : Address) : ByteArray :=
  ⟨#[LEAF_DOMAIN]⟩ ++ addr.hash

private def nodePreimage (left right : Address) : ByteArray :=
  ⟨#[NODE_DOMAIN]⟩ ++ left.hash ++ right.hash

private def nodeAt (arr : Array Address) (i : Nat) : Address :=
  if h : i < arr.size then arr[i]'h else zeroAddress

private def evalRevPath (cur : Address) : List (Address × Bool) → Address
  | [] => cur
  | (sib, isLeft) :: rest =>
    let child := evalRevPath cur rest
    if isLeft then nodeHash sib child else nodeHash child sib

private def topPreimage (leaf : Address) : List (Address × Bool) → ByteArray
  | [] => leafPreimage leaf
  | (sib, isLeft) :: rest =>
    let child := evalRevPath (leafHash leaf) rest
    if isLeft then nodePreimage sib child else nodePreimage child sib

private def levelTower (level : Array Address) (below : List (Array Address)) :
    Array Address × List (Array Address) :=
  if _ : level.size ≤ 1 then
    (level, below)
  else
    levelTower (reduceLevel level) (level :: below)
termination_by level.size
decreasing_by
  simp [reduceLevel]
  omega

private def walkTower (leaves : Array Address) (leaf : Address) :
    Array Address → List (Array Address) → Nat → List (Address × Bool) → Option HashBreak
  | top, below, pos, rpath =>
    if _ : pos < top.size then
      match below with
      | [] =>
        if hl : pos < leaves.size then
          let expected := leaves[pos]'hl
          match rpath with
          | [] =>
            if leaf == expected then none
            else some (.collision (leafPreimage leaf) (leafPreimage expected))
          | _ :: _ =>
            some (.collision (topPreimage leaf rpath) (leafPreimage expected))
        else none
      | next :: rest =>
        if h2 : 2 * pos < next.size then
          let tl := next[2 * pos]'h2
          let tr := nodeAt next (2 * pos + 1)
          match rpath with
          | [] =>
            some (.collision (leafPreimage leaf) (nodePreimage tl tr))
          | (sib, isLeft) :: rrest =>
            let child := evalRevPath (leafHash leaf) rrest
            let pl := if isLeft then sib else child
            let pr := if isLeft then child else sib
            if pl == tl && pr == tr then
              walkTower leaves leaf next rest (if isLeft then 2 * pos + 1 else 2 * pos) rrest
            else
              some (.collision (nodePreimage pl pr) (nodePreimage tl tr))
        else none
    else
      some (.zeroPreimage (topPreimage leaf rpath))

/-- Explicit, computable witness extractor for `verifyMerkleProof` against a
    canonical Merkle tree over `leaves`. Returns `none` when `path` reaches the
    matching leaf `leaves[pathIndex path]? = some leaf` at exact canonical depth,
    and `some hb` carrying a concrete `Address.blake3` collision or zero-sentinel
    preimage otherwise. -/
def extractCanonicalBreak (leaves : Array Address) (leaf : Address) (path : MerklePath) :
    Option HashBreak :=
  let (top, below) := levelTower (leaves.map leafHash) []
  walkTower leaves leaf top below 0 path.toList.reverse

/-- Explicit, computable collision extractor returning a pair of distinct
    `Address.blake3` preimages when `extractCanonicalBreak` yields a collision
    (always the case when `path.size = canonicalDepth leaves.size` and
    `pathIndex path < leaves.size`). -/
def extractCanonicalCollision (leaves : Array Address) (leaf : Address) (path : MerklePath) :
    Option (ByteArray × ByteArray) :=
  match extractCanonicalBreak leaves leaf path with
  | some (.collision a b) => some (a, b)
  | _ => none

private def extractRevPathCollision (leaf₁ leaf₂ : Address) :
    List (Address × Bool) → List (Address × Bool) → Option (ByteArray × ByteArray)
  | [], [] =>
    if leaf₁ == leaf₂ then none
    else some (leafPreimage leaf₁, leafPreimage leaf₂)
  | [], (s₂, b₂) :: r₂ =>
    let c₂ := evalRevPath (leafHash leaf₂) r₂
    some (leafPreimage leaf₁, if b₂ then nodePreimage s₂ c₂ else nodePreimage c₂ s₂)
  | (s₁, b₁) :: r₁, [] =>
    let c₁ := evalRevPath (leafHash leaf₁) r₁
    some (if b₁ then nodePreimage s₁ c₁ else nodePreimage c₁ s₁, leafPreimage leaf₂)
  | (s₁, b₁) :: r₁, (s₂, b₂) :: r₂ =>
    if b₁ == b₂ then
      let c₁ := evalRevPath (leafHash leaf₁) r₁
      let c₂ := evalRevPath (leafHash leaf₂) r₂
      if s₁ == s₂ && c₁ == c₂ then
        extractRevPathCollision leaf₁ leaf₂ r₁ r₂
      else
        let p₁ := if b₁ then nodePreimage s₁ c₁ else nodePreimage c₁ s₁
        let p₂ := if b₂ then nodePreimage s₂ c₂ else nodePreimage c₂ s₂
        some (p₁, p₂)
    else none

/-- Explicit, computable collision extractor for two `MerklePath`s verifying
    against the same root. -/
def extractPathCollision (leaf₁ : Address) (path₁ : MerklePath)
    (leaf₂ : Address) (path₂ : MerklePath) : Option (ByteArray × ByteArray) :=
  extractRevPathCollision leaf₁ leaf₂ path₁.toList.reverse path₂.toList.reverse

private theorem addr_beq_eq_true (a b : Address) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp only [BEq.beq, instBEqAddress.beq, ByteArray.beq, Address.mk.injEq, ByteArray.mk.injEq,
    Array.isEqv_eq_decide]
  simp [Array.ext_iff]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun i hi _ => f i hi⟩, fun ⟨h, f⟩ => ⟨h, fun i hi => f i hi (h ▸ hi)⟩⟩

private theorem blake3_hash_size (x : ByteArray) : (Address.blake3 x).hash.size = 32 := by
  unfold Address.blake3 Address.ofHasher
  exact (Blake3.Rust.Hasher.finalizeWithLength _ 32 Address.digestLen_lt_wordBound).property

/-- Every `leafHash` digest is exactly 32 bytes. -/
theorem leafHash_hash_size (addr : Address) : (leafHash addr).hash.size = 32 :=
  blake3_hash_size _

/-- Every `nodeHash` digest is exactly 32 bytes. -/
theorem nodeHash_hash_size (left right : Address) : (nodeHash left right).hash.size = 32 :=
  blake3_hash_size _

/-- The `zeroAddress` padding sentinel is exactly 32 bytes. -/
theorem zeroAddress_hash_size : zeroAddress.hash.size = 32 := by
  simp [zeroAddress, ZERO_SENTINEL, ByteArray.size]

private theorem byteArray_data_toList_eq_iff (a b : ByteArray) :
    a.data.toList = b.data.toList ↔ a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  constructor
  · intro h; exact congrArg ByteArray.mk (Array.toList_inj.mp h)
  · intro h; cases h; rfl

private theorem leafPreimage_toList (a : Address) :
    (leafPreimage a).data.toList = LEAF_DOMAIN :: a.hash.data.toList := by
  simp [leafPreimage]

private theorem nodePreimage_toList (l r : Address) :
    (nodePreimage l r).data.toList = NODE_DOMAIN :: (l.hash.data.toList ++ r.hash.data.toList) := by
  simp [nodePreimage]

private theorem leafPreimage_inj {a b : Address} (h : leafPreimage a = leafPreimage b) :
    a = b := by
  have hl := congrArg (fun x => x.data.toList) h
  rw [leafPreimage_toList, leafPreimage_toList] at hl
  cases a; cases b
  exact congrArg Address.mk ((byteArray_data_toList_eq_iff _ _).mp (List.cons.inj hl).2)

private theorem leafPreimage_ne_nodePreimage (a l r : Address) :
    leafPreimage a ≠ nodePreimage l r := by
  intro h
  have hl := congrArg (fun x => x.data.toList) h
  rw [leafPreimage_toList, nodePreimage_toList] at hl
  have hd : LEAF_DOMAIN = NODE_DOMAIN := (List.cons.inj hl).1
  cases hd

private theorem nodePreimage_inj_left {l₁ r₁ l₂ r₂ : Address}
    (hsz : l₁.hash.size = l₂.hash.size)
    (h : nodePreimage l₁ r₁ = nodePreimage l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hl := congrArg (fun x => x.data.toList) h
  rw [nodePreimage_toList, nodePreimage_toList] at hl
  have hlen : l₁.hash.data.toList.length = l₂.hash.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]; exact hsz
  have ⟨hl', hr'⟩ := List.append_inj (List.cons.inj hl).2 hlen
  cases l₁; cases r₁; cases l₂; cases r₂
  exact ⟨congrArg Address.mk ((byteArray_data_toList_eq_iff _ _).mp hl'),
         congrArg Address.mk ((byteArray_data_toList_eq_iff _ _).mp hr')⟩

private theorem nodePreimage_inj_right {l₁ r₁ l₂ r₂ : Address}
    (hsz : r₁.hash.size = r₂.hash.size)
    (h : nodePreimage l₁ r₁ = nodePreimage l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hl := congrArg (fun x => x.data.toList) h
  rw [nodePreimage_toList, nodePreimage_toList] at hl
  have hrev := congrArg List.reverse (List.cons.inj hl).2
  rw [List.reverse_append, List.reverse_append] at hrev
  have hlen : r₁.hash.data.toList.reverse.length = r₂.hash.data.toList.reverse.length := by
    rw [List.length_reverse, List.length_reverse, Array.length_toList, Array.length_toList]; exact hsz
  have ⟨hr', hl'⟩ := List.append_inj hrev hlen
  cases l₁; cases r₁; cases l₂; cases r₂
  exact ⟨congrArg Address.mk ((byteArray_data_toList_eq_iff _ _).mp (List.reverse_inj.mp hl')),
         congrArg Address.mk ((byteArray_data_toList_eq_iff _ _).mp (List.reverse_inj.mp hr'))⟩

private theorem blake3_topPreimage (leaf : Address) (rpath : List (Address × Bool)) :
    Address.blake3 (topPreimage leaf rpath) = evalRevPath (leafHash leaf) rpath := by
  cases rpath with
  | nil => rfl
  | cons hd rest =>
    cases hd with | mk sib isLeft =>
    cases isLeft <;> rfl

private theorem evalRevPath_hash_size (cur : Address) (rpath : List (Address × Bool))
    (h : cur.hash.size = 32) : (evalRevPath cur rpath).hash.size = 32 := by
  cases rpath with
  | nil => exact h
  | cons hd rest =>
    cases hd with | mk sib isLeft =>
    cases isLeft <;> exact nodeHash_hash_size _ _

private theorem evalRevPath_append_singleton (cur : Address) (r : List (Address × Bool))
    (sib : Address) (isLeft : Bool) :
    evalRevPath cur (r ++ [(sib, isLeft)]) =
      evalRevPath (if isLeft then nodeHash sib cur else nodeHash cur sib) r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    cases x with | mk s b =>
    simp [evalRevPath, ih]

private theorem evalRevPath_reverse_eq (cur : Address) (l : List (Address × Bool)) :
    evalRevPath cur l.reverse =
      l.foldl (fun current (sibling, isLeft) =>
        if isLeft then nodeHash sibling current else nodeHash current sibling) cur := by
  induction l generalizing cur with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with | mk sib isLeft =>
    rw [List.reverse_cons, evalRevPath_append_singleton, List.foldl_cons, ih]

private theorem evalMerklePath_eq_evalRevPath (cur : Address) (path : MerklePath) :
    evalMerklePath cur path = evalRevPath cur path.toList.reverse := by
  rw [evalMerklePath, ← Array.foldl_toList, evalRevPath_reverse_eq]

/-- Exact recursion equation for `canonicalDepth`. -/
theorem canonicalDepth_eq (n : Nat) :
    canonicalDepth n = if n ≤ 1 then 0 else canonicalDepth ((n + 1) / 2) + 1 := by
  rw [canonicalDepth]; rfl

/-- Exact fold equation for `evalMerklePath`. -/
theorem evalMerklePath_eq_foldl (cur : Address) (path : MerklePath) :
    evalMerklePath cur path =
      path.foldl
        (fun current (sibling, isLeft) =>
          if isLeft then nodeHash sibling current else nodeHash current sibling)
        cur := by rfl

/-- Exact `foldr` equation for `pathIndex`. -/
theorem pathIndex_eq_foldr (path : MerklePath) :
    pathIndex path = path.foldr (fun (_, isLeft) acc => 2 * acc + if isLeft then 1 else 0) 0 := by rfl

/-- Folding an empty `MerklePath` returns the starting digest unchanged. -/
theorem evalMerklePath_empty (cur : Address) : evalMerklePath cur #[] = cur := by
  simp [evalMerklePath]

/-- Folding a `MerklePath` extended with `(sib, isLeft)` applies one `nodeHash`. -/
theorem evalMerklePath_push (cur : Address) (path : MerklePath) (sib : Address) (isLeft : Bool) :
    evalMerklePath cur (path.push (sib, isLeft)) =
      if isLeft then nodeHash sib (evalMerklePath cur path)
      else nodeHash (evalMerklePath cur path) sib := by
  unfold evalMerklePath
  exact Array.foldl_push

/-- `evalMerklePath` preserves the 32-byte digest length. -/
theorem evalMerklePath_hash_size (cur : Address) (path : MerklePath) (h : cur.hash.size = 32) :
    (evalMerklePath cur path).hash.size = 32 := by
  rw [evalMerklePath_eq_evalRevPath]
  exact evalRevPath_hash_size cur _ h

/-- Exact characterization of `verifyMerkleProof`. -/
theorem verifyMerkleProof_iff (root leaf : Address) (path : MerklePath) :
    verifyMerkleProof root leaf path = true ↔ evalMerklePath (leafHash leaf) path = root := by
  unfold verifyMerkleProof evalMerklePath
  exact addr_beq_eq_true _ _

private def walkRevIndex (pos : Nat) : List (Address × Bool) → Nat
  | [] => pos
  | (_, isLeft) :: rest => walkRevIndex (if isLeft then 2 * pos + 1 else 2 * pos) rest

private theorem walkRevIndex_append (pos : Nat) (l₁ l₂ : List (Address × Bool)) :
    walkRevIndex pos (l₁ ++ l₂) = walkRevIndex (walkRevIndex pos l₁) l₂ := by
  induction l₁ generalizing pos with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk _ b =>
    simp [walkRevIndex, ih]

private theorem walkRevIndex_zero_reverse (l : List (Address × Bool)) :
    walkRevIndex 0 l.reverse =
      l.foldr (fun (_, isLeft) acc => 2 * acc + if isLeft then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk _ b =>
    rw [List.reverse_cons, walkRevIndex_append, ih]
    cases b <;> rfl

private theorem walkRevIndex_ge (pos : Nat) (rpath : List (Address × Bool)) :
    pos * 2 ^ rpath.length ≤ walkRevIndex pos rpath := by
  induction rpath generalizing pos with
  | nil => simp [walkRevIndex]
  | cons hd tl ih =>
    cases hd with | mk _ b =>
    simp only [List.length_cons, Nat.pow_succ, walkRevIndex]
    have h1 : pos * (2 ^ tl.length * 2) = (2 * pos) * 2 ^ tl.length := by
      rw [Nat.mul_comm (2 ^ tl.length) 2, ← Nat.mul_assoc, Nat.mul_comm pos 2]
    have h2 : (2 * pos) * 2 ^ tl.length ≤ (if b then 2 * pos + 1 else 2 * pos) * 2 ^ tl.length :=
      Nat.mul_le_mul_right _ (by cases b; exact Nat.le_refl _; exact Nat.le_succ _)
    exact Nat.le_trans (h1 ▸ h2) (ih _)

private theorem pathIndex_list_lt (l : List (Address × Bool)) :
    l.foldr (fun x acc => 2 * acc + if x.2 then 1 else 0) 0 < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons hd tl ih =>
    cases hd with | mk _ b =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    · simp only [↓reduceIte]; omega

/-- The decoded index of a `MerklePath` is strictly below `2 ^ path.size`. -/
theorem pathIndex_lt (path : MerklePath) : pathIndex path < 2 ^ path.size := by
  rw [pathIndex, ← Array.foldr_toList, ← Array.length_toList]
  exact pathIndex_list_lt path.toList

private theorem pathIndex_eq_walkRevIndex (path : MerklePath) :
    pathIndex path = walkRevIndex 0 path.toList.reverse := by
  rw [pathIndex, ← Array.foldr_toList, walkRevIndex_zero_reverse]

private def allHashSize32 (arr : Array Address) : Prop :=
  ∀ i (hi : i < arr.size), arr[i].hash.size = 32

private theorem reduceLevel_size (level : Array Address) :
    (reduceLevel level).size = (level.size + 1) / 2 := by
  simp [reduceLevel]

private theorem reduceLevel_getElem (level : Array Address) (k : Nat)
    (hk : k < (reduceLevel level).size) :
    (reduceLevel level)[k]'hk =
      nodeHash (level[2 * k]'(by rw [reduceLevel_size] at hk; omega))
               (nodeAt level (2 * k + 1)) := by
  simp [reduceLevel, nodeAt]

private theorem reduceLevel_allHashSize32 (level : Array Address) :
    allHashSize32 (reduceLevel level) := by
  intro i hi
  rw [reduceLevel_getElem]
  exact nodeHash_hash_size _ _

private theorem nodeAt_hash_size (arr : Array Address) (hall : allHashSize32 arr) (i : Nat) :
    (nodeAt arr i).hash.size = 32 := by
  unfold nodeAt
  split
  · exact hall i ‹_›
  · exact zeroAddress_hash_size

private def TowerInv (leaves top : Array Address) : List (Array Address) → Prop
  | [] => top = leaves.map leafHash
  | next :: rest => top = reduceLevel next ∧ TowerInv leaves next rest

private theorem towerInv_allHashSize32 {leaves top : Array Address}
    {below : List (Array Address)} (ht : TowerInv leaves top below) : allHashSize32 top := by
  cases below with
  | nil =>
    rw [ht]
    intro i hi
    simp [leafHash_hash_size]
  | cons next rest =>
    rw [ht.1]
    exact reduceLevel_allHashSize32 next

private theorem towerInv_size_bound {leaves top : Array Address}
    {below : List (Array Address)} (ht : TowerInv leaves top below) :
    leaves.size ≤ top.size * 2 ^ below.length := by
  induction below generalizing top with
  | nil =>
    rw [show top = leaves.map leafHash from ht]
    simp
  | cons next rest ih =>
    rcases ht with ⟨htop, hrest⟩
    have h1 := ih hrest
    have h2 : top.size = (next.size + 1) / 2 := by rw [htop, reduceLevel_size]
    have h3 : next.size ≤ 2 * top.size := by omega
    calc leaves.size
        ≤ next.size * 2 ^ rest.length := h1
      _ ≤ (2 * top.size) * 2 ^ rest.length := Nat.mul_le_mul_right _ h3
      _ = top.size * (2 ^ rest.length * 2) := by
          rw [Nat.mul_comm 2 top.size, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ rest.length)]
      _ = top.size * 2 ^ rest.length.succ := rfl

private theorem levelTower_spec (leaves level : Array Address) (below : List (Array Address))
    (hne : 0 < level.size) (ht : TowerInv leaves level below) :
    let res := levelTower level below
    res.1.size = 1 ∧
      (∀ h0 : 0 < res.1.size, res.1[0]'h0 = buildTree level) ∧
      TowerInv leaves res.1 res.2 ∧
      res.2.length = below.length + canonicalDepth level.size := by
  unfold levelTower
  split
  · rename_i hle
    have h1 : level.size = 1 := by omega
    refine ⟨h1, ?_, ht, ?_⟩
    · intro h0
      rw [buildTree]
      simp [hle, getElem!_pos level 0 h0]
    · rw [canonicalDepth]
      simp [hle]
  · rename_i hgt
    have hne' : 0 < (reduceLevel level).size := by rw [reduceLevel_size]; omega
    have ht' : TowerInv leaves (reduceLevel level) (level :: below) := ⟨rfl, ht⟩
    have ih := levelTower_spec leaves (reduceLevel level) (level :: below) hne' ht'
    refine ⟨ih.1, ?_, ih.2.2.1, ?_⟩
    · intro h0
      have hbt : buildTree level = buildTree (reduceLevel level) := by
        rw [buildTree]; simp [hgt]
      exact (ih.2.1 h0).trans hbt.symm
    · have hcd : canonicalDepth level.size = canonicalDepth ((level.size + 1) / 2) + 1 := by
        rw [canonicalDepth]; simp [hgt]
      rw [ih.2.2.2, hcd, reduceLevel_size]
      simp only [List.length_cons]
      omega
termination_by level.size
decreasing_by
  simp [reduceLevel]
  omega

private theorem walkTower_spec (leaves : Array Address) (leaf : Address)
    (top : Array Address) (below : List (Array Address)) (pos : Nat)
    (rpath : List (Address × Bool))
    (ht : TowerInv leaves top below)
    (heq : evalRevPath (leafHash leaf) rpath = nodeAt top pos) :
    match walkTower leaves leaf top below pos rpath with
    | none => leaves[walkRevIndex pos rpath]? = some leaf ∧ rpath.length = below.length
    | some hb =>
      hb.Valid ∧
        (rpath.length = below.length → walkRevIndex pos rpath < leaves.size →
          ∃ a b, hb = .collision a b) := by
  induction below generalizing top pos rpath with
  | nil =>
    by_cases hpos : pos < top.size
    · rw [walkTower]
      simp only [hpos, ↓reduceDIte]
      have htop : top = leaves.map leafHash := ht
      have hl : pos < leaves.size := by simpa [htop] using hpos
      simp only [hl, ↓reduceDIte]
      have hnode : nodeAt top pos = leafHash (leaves[pos]'hl) := by
        simp [nodeAt, htop, hl]
      rw [hnode] at heq
      cases rpath with
      | nil =>
        simp only [evalRevPath] at heq
        dsimp only
        by_cases hbeq : leaf = leaves[pos]'hl
        · simp [walkRevIndex, hl, hbeq, addr_beq_eq_true]
        · have hbf : (leaf == leaves[pos]'hl) = false :=
            Bool.eq_false_iff.mpr fun h => hbeq ((addr_beq_eq_true _ _).mp h)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨fun hpre => hbeq (leafPreimage_inj hpre), heq⟩, fun _ _ => ⟨_, _, rfl⟩⟩
      | cons hd rest =>
        cases hd with | mk sib isLeft =>
        refine ⟨⟨?_, ?_⟩, fun _ _ => ⟨_, _, rfl⟩⟩
        · simp only [topPreimage]
          cases isLeft
          · exact (leafPreimage_ne_nodePreimage _ _ _).symm
          · exact (leafPreimage_ne_nodePreimage _ _ _).symm
        · rw [blake3_topPreimage, heq]; rfl
    · rw [walkTower]
      simp only [hpos, ↓reduceDIte]
      have hnode : nodeAt top pos = zeroAddress := by simp [nodeAt, hpos]
      rw [hnode] at heq
      refine ⟨?_, ?_⟩
      · exact (blake3_topPreimage leaf rpath).trans heq
      · intro hlen hidx
        have htop : top = leaves.map leafHash := ht
        have hge := walkRevIndex_ge pos rpath
        simp only [List.length_nil] at hlen
        rw [hlen, Nat.pow_zero, Nat.mul_one] at hge
        have : pos < top.size := by simp only [htop, Array.size_map]; omega
        exact absurd this hpos
  | cons next rest ih =>
    rcases ht with ⟨htop, hrest⟩
    by_cases hpos : pos < top.size
    · rw [walkTower]
      simp only [hpos, ↓reduceDIte]
      have hpos' : pos < (reduceLevel next).size := htop ▸ hpos
      have h2 : 2 * pos < next.size := by rw [reduceLevel_size] at hpos'; omega
      simp only [h2, ↓reduceDIte]
      have hnode : nodeAt top pos = nodeHash (next[2 * pos]'h2) (nodeAt next (2 * pos + 1)) := by
        simp only [nodeAt, hpos, ↓reduceDIte]
        subst htop
        exact reduceLevel_getElem next pos hpos'
      rw [hnode] at heq
      cases rpath with
      | nil =>
        simp only [evalRevPath] at heq
        exact ⟨⟨leafPreimage_ne_nodePreimage _ _ _, heq⟩, fun _ _ => ⟨_, _, rfl⟩⟩
      | cons hd rrest =>
        cases hd with | mk sib isLeft =>
        simp only [evalRevPath] at heq
        dsimp only
        have hall := towerInv_allHashSize32 hrest
        have htl_sz : (next[2 * pos]'h2).hash.size = 32 := hall (2 * pos) h2
        have htr_sz : (nodeAt next (2 * pos + 1)).hash.size = 32 := nodeAt_hash_size next hall _
        have hc_sz : (evalRevPath (leafHash leaf) rrest).hash.size = 32 :=
          evalRevPath_hash_size _ _ (leafHash_hash_size leaf)
        by_cases hboth :
            (if isLeft then sib else evalRevPath (leafHash leaf) rrest) = next[2 * pos]'h2 ∧
            (if isLeft then evalRevPath (leafHash leaf) rrest else sib) = nodeAt next (2 * pos + 1)
        · have hbt : ((if isLeft then sib else evalRevPath (leafHash leaf) rrest) == next[2 * pos]'h2 &&
              (if isLeft then evalRevPath (leafHash leaf) rrest else sib) == nodeAt next (2 * pos + 1)) = true := by
            simp [addr_beq_eq_true, hboth.1, hboth.2]
          simp only [hbt, ↓reduceIte]
          have hchild : evalRevPath (leafHash leaf) rrest =
              nodeAt next (if isLeft then 2 * pos + 1 else 2 * pos) := by
            cases isLeft
            · simpa [nodeAt, h2] using hboth.1
            · simpa using hboth.2
          have hrec := ih next (if isLeft then 2 * pos + 1 else 2 * pos) rrest hrest hchild
          cases hwt : walkTower leaves leaf next rest
              (if isLeft then 2 * pos + 1 else 2 * pos) rrest with
          | none =>
            rw [hwt] at hrec
            exact ⟨by simpa [walkRevIndex] using hrec.1, by simp [hrec.2]⟩
          | some hb =>
            rw [hwt] at hrec
            exact ⟨hrec.1, fun hlen hidx =>
              hrec.2 (by simp at hlen; exact hlen) (by simpa [walkRevIndex] using hidx)⟩
        · have hbf : ((if isLeft then sib else evalRevPath (leafHash leaf) rrest) == next[2 * pos]'h2 &&
              (if isLeft then evalRevPath (leafHash leaf) rrest else sib) == nodeAt next (2 * pos + 1)) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, addr_beq_eq_true] at h
              exact hboth h
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨?_, ?_⟩, fun _ _ => ⟨_, _, rfl⟩⟩
          · intro hpre
            apply hboth
            cases isLeft
            · exact nodePreimage_inj_left (hc_sz.trans htl_sz.symm) hpre
            · exact nodePreimage_inj_right (hc_sz.trans htr_sz.symm) hpre
          · cases isLeft <;> exact heq
    · rw [walkTower]
      simp only [hpos, ↓reduceDIte]
      have hnode : nodeAt top pos = zeroAddress := by simp [nodeAt, hpos]
      rw [hnode] at heq
      refine ⟨?_, ?_⟩
      · exact (blake3_topPreimage leaf rpath).trans heq
      · intro hlen hidx
        have hge := walkRevIndex_ge pos rpath
        have hbd := towerInv_size_bound (leaves := leaves) (top := top)
          (below := next :: rest) ⟨htop, hrest⟩
        rw [hlen] at hge
        have hmul : pos * 2 ^ (next :: rest).length < top.size * 2 ^ (next :: rest).length :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hge hidx) hbd
        exact absurd (Nat.lt_of_mul_lt_mul_right hmul) hpos

private theorem isStrictlySortedAddrs_of_forall (xs : Array Address)
    (h : ∀ i (hi : i + 1 < xs.size), xs[i].cmpBytes xs[i + 1] = .lt) :
    isStrictlySortedAddrs xs = true := by
  have hbne : (Ordering.lt != Ordering.lt) = false := by decide
  have hlist : ∀ (l : List Nat), (∀ j ∈ l, 1 ≤ j ∧ j < xs.size) →
      forIn (m := Id) l ((none : Option Bool), ())
        (fun j _ =>
          if (xs[j - 1]!.cmpBytes xs[j]! != .lt) = true then
            pure (ForInStep.done (some false, ()))
          else
            pure (ForInStep.yield (none, ()))) =
      (none, ()) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons j rest ih =>
      obtain ⟨h1, hlt⟩ := hl j List.mem_cons_self
      have hcmp : (xs[j - 1]'(by omega)).cmpBytes (xs[j]'hlt) = .lt := by
        have := h (j - 1) (by omega)
        have heq : j - 1 + 1 = j := by omega
        simpa [heq] using this
      simp only [List.forIn_cons, getElem!_pos xs (j - 1) (by omega), getElem!_pos xs j hlt,
        hcmp, hbne, Bool.false_eq_true, ↓reduceIte]
      exact ih fun k hk => hl k (List.mem_cons_of_mem j hk)
  unfold isStrictlySortedAddrs
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  have hres := hlist (List.range' 1 (xs.size - 1) 1) fun j hj => by
    simp only [List.mem_range', Nat.one_mul] at hj
    omega
  rw [hres]
  rfl


private theorem merkleRootCanonical_eq_buildTree (leaves : Array Address)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hne : 0 < leaves.size) (hsize : leaves.size ≤ 512) :
    merkleRootCanonical leaves = some (buildTree (leaves.map leafHash)) := by
  unfold merkleRootCanonical
  have hs := isStrictlySortedAddrs_of_forall leaves hsorted
  simp only [hs, ↓reduceIte, Array.isEmpty_iff_size_eq_zero,
    show ¬ (leaves.size = 0) by omega]
  by_cases h1 : leaves.size = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    congr 1
    rw [buildTree]
    simp [h1]
  · have hbeq : (leaves.size == 1) = false := beq_false_of_ne h1
    simp [hbeq, hsize]

/-- A canonical Merkle root over strictly sorted leaves implies the leaf array is non-empty. -/
theorem merkleRootCanonical_nonempty (leaves : Array Address) (root : Address)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hroot : merkleRootCanonical leaves = some root) : 0 < leaves.size := by
  by_cases h0 : leaves.size = 0
  · unfold merkleRootCanonical at hroot
    have hs := isStrictlySortedAddrs_of_forall leaves hsorted
    simp [hs, h0] at hroot
    exact absurd (Array.size_eq_zero_iff.mp h0) hroot.1
  · omega

private theorem reduceLevel_pair (a b : Address) :
    reduceLevel #[a, b] = #[nodeHash a b] := by
  apply Array.ext
  · simp [reduceLevel_size]
  · intro i hi _
    have hi0 : i = 0 := by simp [reduceLevel_size] at hi; omega
    subst hi0
    simp [reduceLevel_getElem, nodeAt]

private theorem reduceLevel_triple (a b c : Address) :
    reduceLevel #[a, b, c] = #[nodeHash a b, nodeHash c zeroAddress] := by
  apply Array.ext
  · simp [reduceLevel_size]
  · intro i hi _
    rw [reduceLevel_getElem]
    simp only [reduceLevel_size, List.size_toArray, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simp [nodeAt]
    | 1 => simp [nodeAt]

/-- Canonical Merkle root of a single leaf is `leafHash a`. -/
theorem merkleRootCanonical_singleton (a : Address) :
    merkleRootCanonical #[a] = some (leafHash a) := by
  have hs : ∀ i (hi : i + 1 < (#[a] : Array Address).size),
      (#[a] : Array Address)[i].cmpBytes (#[a] : Array Address)[i + 1] = .lt := by
    intro i hi; simp at hi
  rw [merkleRootCanonical_eq_buildTree #[a] hs (by simp) (by simp)]
  simp [buildTree]

/-- Canonical Merkle root of two strictly ordered leaves `a < b`. -/
theorem merkleRootCanonical_pair (a b : Address) (hlt : a.cmpBytes b = .lt) :
    merkleRootCanonical #[a, b] = some (nodeHash (leafHash a) (leafHash b)) := by
  have hs : ∀ i (hi : i + 1 < (#[a, b] : Array Address).size),
      (#[a, b] : Array Address)[i].cmpBytes (#[a, b] : Array Address)[i + 1] = .lt := by
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst this; exact hlt
  have hmap : (#[a, b] : Array Address).map leafHash = #[leafHash a, leafHash b] := by
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with | 0 => simp | 1 => simp
  rw [merkleRootCanonical_eq_buildTree #[a, b] hs (by simp) (by simp), hmap]
  rw [buildTree]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceDIte, reduceLevel_pair]
  rw [buildTree]
  simp

/-- Canonical Merkle root of three strictly ordered leaves `a < b < c`
    (with the trailing odd slot padded by `zeroAddress`). -/
theorem merkleRootCanonical_triple (a b c : Address)
    (hab : a.cmpBytes b = .lt) (hbc : b.cmpBytes c = .lt) :
    merkleRootCanonical #[a, b, c] =
      some (nodeHash (nodeHash (leafHash a) (leafHash b)) (nodeHash (leafHash c) zeroAddress)) := by
  have hs : ∀ i (hi : i + 1 < (#[a, b, c] : Array Address).size),
      (#[a, b, c] : Array Address)[i].cmpBytes (#[a, b, c] : Array Address)[i + 1] = .lt := by
    intro i hi
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
  have hmap : (#[a, b, c] : Array Address).map leafHash = #[leafHash a, leafHash b, leafHash c] := by
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with | 0 => simp | 1 => simp | 2 => simp
  rw [merkleRootCanonical_eq_buildTree #[a, b, c] hs (by simp) (by simp), hmap]
  rw [buildTree]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceDIte, reduceLevel_triple]
  rw [buildTree]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceDIte, reduceLevel_pair]
  rw [buildTree]
  simp

/-- Canonical Merkle proof for a single leaf `a` is the empty path. -/
theorem merkleProofCanonical_singleton (a : Address) :
    merkleProofCanonical #[a] a = some #[] := by
  have hs : isStrictlySortedAddrs #[a] = true :=
    isStrictlySortedAddrs_of_forall #[a] fun i hi => by simp at hi
  unfold merkleProofCanonical
  simp [hs, Array.findIdx?, Array.findIdx?.loop, addr_beq_eq_true]

/-- Canonical Merkle proof for the left leaf `a` of a strictly ordered pair `#[a, b]`. -/
theorem merkleProofCanonical_pair_left (a b : Address) (hlt : a.cmpBytes b = .lt) :
    merkleProofCanonical #[a, b] a = some #[(leafHash b, false)] := by
  have hs : isStrictlySortedAddrs #[a, b] = true :=
    isStrictlySortedAddrs_of_forall #[a, b] fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hlt
  have hmap : (#[a, b] : Array Address).map leafHash = #[leafHash a, leafHash b] := by
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with | 0 => simp | 1 => simp
  unfold merkleProofCanonical
  simp only [hs, ↓reduceIte, Array.isEmpty_iff_size_eq_zero, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_ne_zero,
    Array.findIdx?, Array.findIdx?.loop, Nat.zero_lt_succ, ↓reduceDIte,
    List.getElem_toArray, List.getElem_cons_zero, addr_beq_eq_true, Nat.reduceBEq,
    Bool.false_eq_true, hmap]
  unfold merkleProofCanonical.go
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceDIte, proofStep, reduceLevel_pair,
    Nat.zero_xor, Nat.lt_add_one, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero, Nat.zero_mod, Nat.reduceBEq, Nat.zero_div, Array.push_empty]
  unfold merkleProofCanonical.go
  simp

/-- Canonical Merkle proof for the right leaf `b` of a strictly ordered pair `#[a, b]`. -/
theorem merkleProofCanonical_pair_right (a b : Address)
    (hlt : a.cmpBytes b = .lt) (hne : a ≠ b) :
    merkleProofCanonical #[a, b] b = some #[(leafHash a, true)] := by
  have hs : isStrictlySortedAddrs #[a, b] = true :=
    isStrictlySortedAddrs_of_forall #[a, b] fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hlt
  have hneq : (a == b) = false :=
    Bool.eq_false_iff.mpr fun h => hne ((addr_beq_eq_true a b).mp h)
  have hmap : (#[a, b] : Array Address).map leafHash = #[leafHash a, leafHash b] := by
    apply Array.ext
    · simp
    · intro i hi _
      simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at hi
      match i with | 0 => simp | 1 => simp
  unfold merkleProofCanonical
  simp only [hs, ↓reduceIte, Array.isEmpty_iff_size_eq_zero, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_ne_zero,
    Array.findIdx?, Array.findIdx?.loop, Nat.zero_lt_succ, ↓reduceDIte,
    List.getElem_toArray, List.getElem_cons_zero, hneq, Bool.false_eq_true,
    Nat.zero_add, Nat.lt_add_one, List.getElem_cons_succ, addr_beq_eq_true,
    Nat.reduceBEq, hmap]
  unfold merkleProofCanonical.go
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceDIte, proofStep, reduceLevel_pair,
    Nat.xor_self, Nat.zero_lt_succ, List.getElem_toArray, List.getElem_cons_zero,
    beq_self_eq_true, Nat.reduceDiv, Array.push_empty]
  unfold merkleProofCanonical.go
  simp

/-- **Soundness of `verifyMerkleProof` against `merkleRootCanonical`** (for
    strictly sorted leaf arrays with `leaves.size ≤ 512`):
    whenever `merkleRootCanonical leaves = some root` and
    `verifyMerkleProof root leaf path = true`, the explicit extractor
    `extractCanonicalBreak leaves leaf path` returns either `none` — proving
    `leaves[pathIndex path]? = some leaf` and `path.size = canonicalDepth leaves.size` —
    or `some hb` carrying a valid `Address.blake3` collision or zero-sentinel
    preimage. -/
theorem verifyMerkleProof_merkleRootCanonical (leaves : Array Address)
    (root leaf : Address) (path : MerklePath)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hver : verifyMerkleProof root leaf path = true) :
    match extractCanonicalBreak leaves leaf path with
    | none => leaves[pathIndex path]? = some leaf ∧ path.size = canonicalDepth leaves.size
    | some hb => hb.Valid := by
  have hne := merkleRootCanonical_nonempty leaves root hsorted hroot
  have hbt := merkleRootCanonical_eq_buildTree leaves hsorted hne hsize
  rw [hbt, Option.some.injEq] at hroot
  have heval : evalRevPath (leafHash leaf) path.toList.reverse = root := by
    rw [← evalMerklePath_eq_evalRevPath]
    exact (verifyMerkleProof_iff root leaf path).mp hver
  have hspec := levelTower_spec leaves (leaves.map leafHash) [] (by simp [hne]) rfl
  unfold extractCanonicalBreak
  generalize hlt : levelTower (leaves.map leafHash) [] = res at hspec ⊢
  rcases res with ⟨top, below⟩
  dsimp only at hspec ⊢
  rcases hspec with ⟨htop_sz, htop0, htinv, hblen⟩
  have h0 : 0 < top.size := by omega
  have htop_eq : evalRevPath (leafHash leaf) path.toList.reverse = nodeAt top 0 := by
    simp only [nodeAt, h0, ↓reduceDIte, htop0 h0, hroot, heval]
  have hwt := walkTower_spec leaves leaf top below 0 path.toList.reverse htinv htop_eq
  rw [pathIndex_eq_walkRevIndex]
  cases hx : walkTower leaves leaf top below 0 path.toList.reverse with
  | none =>
    rw [hx] at hwt
    refine ⟨hwt.1, ?_⟩
    simpa [List.length_nil, Nat.zero_add, Array.size_map, List.length_reverse] using
      hwt.2.trans hblen
  | some hb =>
    rw [hx] at hwt
    exact hwt.1

/-- **Collision-only soundness corollary** when `path` has the exact canonical
    depth and an in-range decoded index `pathIndex path < leaves.size`:
    no `zeroAddress` padding slot can be reached, so `extractCanonicalCollision`
    returns either `none` (proving `leaves[pathIndex path]? = some leaf`) or a
    concrete pair of distinct `Address.blake3` preimages `(a, b)`. -/
theorem verifyMerkleProof_merkleRootCanonical_collision (leaves : Array Address)
    (root leaf : Address) (path : MerklePath)
    (hsorted : ∀ i (hi : i + 1 < leaves.size), leaves[i].cmpBytes leaves[i + 1] = .lt)
    (hsize : leaves.size ≤ 512)
    (hroot : merkleRootCanonical leaves = some root)
    (hdepth : path.size = canonicalDepth leaves.size)
    (hidx : pathIndex path < leaves.size)
    (hver : verifyMerkleProof root leaf path = true) :
    match extractCanonicalCollision leaves leaf path with
    | none => leaves[pathIndex path]? = some leaf
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have hne := merkleRootCanonical_nonempty leaves root hsorted hroot
  have hbt := merkleRootCanonical_eq_buildTree leaves hsorted hne hsize
  rw [hbt, Option.some.injEq] at hroot
  have heval : evalRevPath (leafHash leaf) path.toList.reverse = root := by
    rw [← evalMerklePath_eq_evalRevPath]
    exact (verifyMerkleProof_iff root leaf path).mp hver
  have hspec := levelTower_spec leaves (leaves.map leafHash) [] (by simp [hne]) rfl
  unfold extractCanonicalCollision extractCanonicalBreak
  generalize hlt : levelTower (leaves.map leafHash) [] = res at hspec ⊢
  rcases res with ⟨top, below⟩
  dsimp only at hspec ⊢
  rcases hspec with ⟨htop_sz, htop0, htinv, hblen⟩
  have h0 : 0 < top.size := by omega
  have htop_eq : evalRevPath (leafHash leaf) path.toList.reverse = nodeAt top 0 := by
    simp only [nodeAt, h0, ↓reduceDIte, htop0 h0, hroot, heval]
  have hwt := walkTower_spec leaves leaf top below 0 path.toList.reverse htinv htop_eq
  rw [pathIndex_eq_walkRevIndex] at hidx ⊢
  cases hx : walkTower leaves leaf top below 0 path.toList.reverse with
  | none =>
    rw [hx] at hwt
    exact hwt.1
  | some hb =>
    rw [hx] at hwt
    simp only [List.length_nil, Nat.zero_add, Array.size_map] at hblen
    have hlen : path.toList.reverse.length = below.length := by
      rw [List.length_reverse, Array.length_toList, hdepth, hblen]
    obtain ⟨a, b, rfl⟩ := hwt.2 hlen hidx
    exact hwt.1

private theorem extractRevPathCollision_valid (leaf₁ leaf₂ : Address) :
    ∀ r₁ r₂, evalRevPath (leafHash leaf₁) r₁ = evalRevPath (leafHash leaf₂) r₂ →
      ∀ a b, extractRevPathCollision leaf₁ leaf₂ r₁ r₂ = some (a, b) →
        a ≠ b ∧ Address.blake3 a = Address.blake3 b
  | [], [], heq, a, b, hres => by
    unfold extractRevPathCollision at hres
    split at hres
    · cases hres
    · rename_i hneq
      cases hres
      refine ⟨fun hpre => hneq ((addr_beq_eq_true _ _).mpr (leafPreimage_inj hpre)), heq⟩
  | [], (s₂, b₂) :: r₂, heq, a, b, hres => by
    unfold extractRevPathCollision at hres
    cases hres
    cases b₂
    · exact ⟨leafPreimage_ne_nodePreimage _ _ _, heq⟩
    · exact ⟨leafPreimage_ne_nodePreimage _ _ _, heq⟩
  | (s₁, b₁) :: r₁, [], heq, a, b, hres => by
    unfold extractRevPathCollision at hres
    cases hres
    cases b₁
    · exact ⟨(leafPreimage_ne_nodePreimage _ _ _).symm, heq⟩
    · exact ⟨(leafPreimage_ne_nodePreimage _ _ _).symm, heq⟩
  | (s₁, b₁) :: r₁, (s₂, b₂) :: r₂, heq, a, b, hres => by
    unfold extractRevPathCollision at hres
    dsimp only at hres
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      by_cases hboth : s₁ = s₂ ∧ evalRevPath (leafHash leaf₁) r₁ = evalRevPath (leafHash leaf₂) r₂
      · have hbt : (s₁ == s₂ && evalRevPath (leafHash leaf₁) r₁ == evalRevPath (leafHash leaf₂) r₂) = true := by
          simp [addr_beq_eq_true, hboth.1, hboth.2]
        rw [hbt] at hres
        exact extractRevPathCollision_valid leaf₁ leaf₂ r₁ r₂ hboth.2 a b hres
      · have hbf : (s₁ == s₂ && evalRevPath (leafHash leaf₁) r₁ == evalRevPath (leafHash leaf₂) r₂) = false :=
          Bool.eq_false_iff.mpr fun h => by
            simp only [Bool.and_eq_true, addr_beq_eq_true] at h
            exact hboth h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        simp only [evalRevPath] at heq
        have hc1 := evalRevPath_hash_size _ r₁ (leafHash_hash_size leaf₁)
        have hc2 := evalRevPath_hash_size _ r₂ (leafHash_hash_size leaf₂)
        cases b₁
        · refine ⟨fun hpre => hboth ?_, heq⟩
          have ⟨hc, hs⟩ := nodePreimage_inj_left (hc1.trans hc2.symm) hpre
          exact ⟨hs, hc⟩
        · refine ⟨fun hpre => hboth ?_, heq⟩
          have ⟨hs, hc⟩ := nodePreimage_inj_right (hc1.trans hc2.symm) hpre
          exact ⟨hs, hc⟩
    · have hbf : (b₁ == b₂) = false := Bool.eq_false_iff.mpr fun h => hb (beq_iff_eq.mp h)
      simp [hbf] at hres

private theorem extractRevPathCollision_eq_dirs (leaf₁ leaf₂ : Address) :
    ∀ r₁ r₂, r₁.map (·.2) = r₂.map (·.2) →
      extractRevPathCollision leaf₁ leaf₂ r₁ r₂ = none →
      leaf₁ = leaf₂ ∧ r₁ = r₂
  | [], [], _, hnone => by
    unfold extractRevPathCollision at hnone
    split at hnone
    · rename_i hb; exact ⟨(addr_beq_eq_true _ _).mp hb, rfl⟩
    · cases hnone
  | [], _ :: _, hdirs, _ => by cases hdirs
  | _ :: _, [], hdirs, _ => by cases hdirs
  | (s₁, b₁) :: r₁, (s₂, b₂) :: r₂, hdirs, hnone => by
    have ⟨hb, hr⟩ := List.cons.inj hdirs
    subst hb
    unfold extractRevPathCollision at hnone
    simp only [beq_self_eq_true, ↓reduceIte] at hnone
    split at hnone
    · rename_i hboth
      simp only [Bool.and_eq_true, addr_beq_eq_true] at hboth
      have ⟨hlf, hrr⟩ := extractRevPathCollision_eq_dirs leaf₁ leaf₂ r₁ r₂ hr hnone
      exact ⟨hlf, by rw [hboth.1, hrr]⟩
    · cases hnone

private theorem extractRevPathCollision_strict_prefix (leaf₁ leaf₂ : Address) :
    ∀ r₁ r₂ suf, suf ≠ [] → r₂.map (·.2) = r₁.map (·.2) ++ suf →
      extractRevPathCollision leaf₁ leaf₂ r₁ r₂ ≠ none
  | [], [], suf, hsuf, hdirs => by
    simp at hdirs
    exact False.elim (hsuf hdirs)
  | [], (s₂, b₂) :: r₂, _, _, _ => by
    simp [extractRevPathCollision]
  | (s₁, b₁) :: r₁, [], _, _, hdirs => by
    cases hdirs
  | (s₁, b₁) :: r₁, (s₂, b₂) :: r₂, suf, hsuf, hdirs => by
    have ⟨hb, hr⟩ := List.cons.inj hdirs
    subst hb
    unfold extractRevPathCollision
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · exact extractRevPathCollision_strict_prefix leaf₁ leaf₂ r₁ r₂ suf hsuf hr
    · simp

/-- Whenever two paths verify against the same root and `extractPathCollision`
    returns `some (a, b)`, `(a, b)` is a genuine `Address.blake3` collision. -/
theorem extractPathCollision_valid (root leaf₁ leaf₂ : Address) (path₁ path₂ : MerklePath)
    (h₁ : verifyMerkleProof root leaf₁ path₁ = true)
    (h₂ : verifyMerkleProof root leaf₂ path₂ = true)
    (a b : ByteArray)
    (hres : extractPathCollision leaf₁ path₁ leaf₂ path₂ = some (a, b)) :
    a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  have he1 : evalRevPath (leafHash leaf₁) path₁.toList.reverse = root := by
    rw [← evalMerklePath_eq_evalRevPath]; exact (verifyMerkleProof_iff _ _ _).mp h₁
  have he2 : evalRevPath (leafHash leaf₂) path₂.toList.reverse = root := by
    rw [← evalMerklePath_eq_evalRevPath]; exact (verifyMerkleProof_iff _ _ _).mp h₂
  exact extractRevPathCollision_valid leaf₁ leaf₂ _ _ (he1.trans he2.symm) a b hres

/-- **Two-proof binding:** two verifying paths against the same root with
    identical direction bits agree on both leaf and path, or
    `extractPathCollision` exhibits a concrete `Address.blake3` collision. -/
theorem verifyMerkleProof_binding (root leaf₁ leaf₂ : Address) (path₁ path₂ : MerklePath)
    (hdirs : path₁.map (·.2) = path₂.map (·.2))
    (h₁ : verifyMerkleProof root leaf₁ path₁ = true)
    (h₂ : verifyMerkleProof root leaf₂ path₂ = true) :
    match extractPathCollision leaf₁ path₁ leaf₂ path₂ with
    | none => leaf₁ = leaf₂ ∧ path₁ = path₂
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  cases hx : extractPathCollision leaf₁ path₁ leaf₂ path₂ with
  | none =>
    have hdl : path₁.toList.reverse.map (·.2) = path₂.toList.reverse.map (·.2) := by
      have : path₁.toList.map (·.2) = path₂.toList.map (·.2) := by
        simpa [Array.toList_map] using congrArg Array.toList hdirs
      rw [List.map_reverse, List.map_reverse, this]
    have ⟨hlf, hrev⟩ := extractRevPathCollision_eq_dirs leaf₁ leaf₂ _ _ hdl hx
    exact ⟨hlf, Array.toList_inj.mp (List.reverse_inj.mp hrev)⟩
  | some p =>
    exact extractPathCollision_valid root leaf₁ leaf₂ path₁ path₂ h₁ h₂ p.1 p.2 hx

/-- **Domain-separated depth binding:** if `path₁`'s direction bits are a strict
    suffix of `path₂`'s direction bits (so `path₁`'s leaf sits at an internal
    node of `path₂`), then `extractPathCollision` always exhibits a concrete
    `Address.blake3` collision. -/
theorem verifyMerkleProof_prefix_collision (root leaf₁ leaf₂ : Address)
    (path₁ path₂ : MerklePath) (pre : List Bool) (hpre : pre ≠ [])
    (hdirs : (path₂.map (·.2)).toList = pre ++ (path₁.map (·.2)).toList)
    (h₁ : verifyMerkleProof root leaf₁ path₁ = true)
    (h₂ : verifyMerkleProof root leaf₂ path₂ = true) :
    match extractPathCollision leaf₁ path₁ leaf₂ path₂ with
    | none => False
    | some (a, b) => a ≠ b ∧ Address.blake3 a = Address.blake3 b := by
  cases hx : extractPathCollision leaf₁ path₁ leaf₂ path₂ with
  | none =>
    have hdl : path₂.toList.reverse.map (·.2) =
        path₁.toList.reverse.map (·.2) ++ pre.reverse := by
      simp only [Array.toList_map] at hdirs
      rw [List.map_reverse, List.map_reverse, hdirs, List.reverse_append]
    exact extractRevPathCollision_strict_prefix leaf₁ leaf₂ _ _ pre.reverse
      (fun h => hpre (List.reverse_eq_nil_iff.mp h)) hdl hx
  | some p =>
    exact extractPathCollision_valid root leaf₁ leaf₂ path₁ path₂ h₁ h₂ p.1 p.2 hx

/-! ## `Ix 1.0` Single-Compression `128 B` `BLAKE2b-512` Merkle Trees (`V1`) -/

section V1

open Ix.Crypto.Blake2b512

/-- Fixed 64-byte zero sentinel for `Ix 1.0` canonical odd-level padding. -/
def zeroAddressV1 : AddressV1 := AddressV1.zero

/-- `Ix 1.0` leaf hash: single-block `BLAKE2b-512(personal = "ix/mrk/leaf/v1\0\0", addr[64])`.
Domain separation lives strictly in the RFC 7693 `personal` parameter block. -/
def leafHashV1 (addr : AddressV1) : AddressV1 :=
  ⟨(hashWithSaltPersonal ByteArray.empty DomainTag.ixMrkLeaf.personal addr.hash).toBytes⟩

/-- `Ix 1.0` internal-node hash: exact single-compression 128-byte
`BLAKE2b-512(personal = "ix/mrk/node/v1\0\0", left[64] || right[64])`
(zero prefix byte, avoiding a 129-byte two-block spill). -/
def nodeHashV1 (left right : AddressV1) : AddressV1 :=
  match Digest64.ofBytes? left.hash, Digest64.ofBytes? right.hash with
  | some l, some r =>
    ⟨(hashPair64WithSaltPersonal ByteArray.empty DomainTag.ixMrkNode.personal l r).toBytes⟩
  | _, _ =>
    ⟨(hashWithSaltPersonal ByteArray.empty DomainTag.ixMrkNode.personal
      (left.hash ++ right.hash)).toBytes⟩

/-- O(1) free-form join of two `Ix 1.0` Merkle subtree roots (1 compression). -/
@[inline] def merkleJoinV1 (left right : AddressV1) : AddressV1 :=
  nodeHashV1 left right

private def isStrictlySortedAddrsV1 (xs : Array AddressV1) : Bool := Id.run do
  for i in [1:xs.size] do
    if xs[i - 1]!.cmpBytes xs[i]! != .lt then
      return false
  return true

private def sortAddrsV1 (xs : Array AddressV1) : Array AddressV1 :=
  xs.qsort fun a b => a.cmpBytes b == .lt

private def dedupSortedAddrsV1 (xs : Array AddressV1) : Array AddressV1 := Id.run do
  if xs.isEmpty then return #[]
  let mut result : Array AddressV1 := (Array.emptyWithCapacity xs.size).push xs[0]!
  for i in [1:xs.size] do
    if !(xs[i]! == xs[i - 1]!) then
      result := result.push xs[i]!
  return result

private def reduceLevelV1 (level : Array AddressV1) : Array AddressV1 :=
  Array.ofFn (n := (level.size + 1) / 2) fun ⟨k, hk⟩ =>
    let l := level[2 * k]'(by omega)
    let r := if h : 2 * k + 1 < level.size then level[2 * k + 1]'h else zeroAddressV1
    nodeHashV1 l r

private def buildTreeV1 (level : Array AddressV1) : AddressV1 :=
  if _ : level.size ≤ 1 then level[0]!
  else buildTreeV1 (reduceLevelV1 level)
termination_by level.size
decreasing_by
  simp [reduceLevelV1]
  omega

/-- Build the canonical `Ix 1.0` Merkle root over 64-byte `AddressV1` leaves. -/
def merkleRootCanonicalV1 (leaves : Array AddressV1) : Option AddressV1 :=
  let sorted :=
    if isStrictlySortedAddrsV1 leaves then leaves
    else dedupSortedAddrsV1 (sortAddrsV1 leaves)
  if sorted.isEmpty then
    none
  else if sorted.size == 1 then
    some (leafHashV1 sorted[0]!)
  else
    some (buildTreeV1 (sorted.map leafHashV1))

/-- An `Ix 1.0` Merkle membership path step: `(sibling, isLeft)`. -/
abbrev MerklePathV1 := Array (AddressV1 × Bool)

private def proofStepV1 (level : Array AddressV1) (pos : Nat) :
    Array AddressV1 × AddressV1 × Bool × Nat :=
  let siblingIdx := pos ^^^ 1
  let sibling := if h : siblingIdx < level.size then level[siblingIdx] else zeroAddressV1
  let isLeft := pos % 2 == 1
  (reduceLevelV1 level, sibling, isLeft, pos / 2)

/-- Produce a canonical membership proof for `target` in the `Ix 1.0` tree. -/
def merkleProofCanonicalV1 (leaves : Array AddressV1) (target : AddressV1) :
    Option MerklePathV1 :=
  let sorted :=
    if isStrictlySortedAddrsV1 leaves then leaves
    else dedupSortedAddrsV1 (sortAddrsV1 leaves)
  if sorted.isEmpty then none
  else
    match sorted.findIdx? (fun a => a == target) with
    | none => none
    | some idx =>
      if sorted.size == 1 then some #[]
      else some (go (sorted.map leafHashV1) idx #[])
  where
    go (level : Array AddressV1) (pos : Nat) (acc : MerklePathV1) : MerklePathV1 :=
      if _ : level.size ≤ 1 then acc
      else
        let step := proofStepV1 level pos
        go step.1 step.2.2.2 (acc.push (step.2.1, step.2.2.1))
    termination_by level.size
    decreasing_by
      simp [proofStepV1, reduceLevelV1]
      omega

/-- Fold an `Ix 1.0` `MerklePathV1` upward from `cur`. -/
def evalMerklePathV1 (cur : AddressV1) (path : MerklePathV1) : AddressV1 :=
  path.foldl
    (fun current (sibling, isLeft) =>
      if isLeft then nodeHashV1 sibling current else nodeHashV1 current sibling)
    cur

/-- Verify an `Ix 1.0` Merkle membership proof against any canonical or joined root. -/
def verifyMerkleProofV1 (root leaf : AddressV1) (path : MerklePathV1) : Bool :=
  evalMerklePathV1 (leafHashV1 leaf) path == root

theorem zeroAddressV1_hash_size : zeroAddressV1.hash.size = 64 :=
  AddressV1.zero_hash_size

theorem leafHashV1_hash_size (addr : AddressV1) : (leafHashV1 addr).hash.size = 64 :=
  Digest64.toBytes_size _

theorem nodeHashV1_hash_size (left right : AddressV1) :
    (nodeHashV1 left right).hash.size = 64 := by
  unfold nodeHashV1
  split <;> exact Digest64.toBytes_size _

theorem evalMerklePathV1_hash_size (cur : AddressV1) (path : MerklePathV1)
    (h : cur.hash.size = 64) : (evalMerklePathV1 cur path).hash.size = 64 := by
  unfold evalMerklePathV1
  rw [← Array.foldl_toList]
  induction path.toList generalizing cur with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with | mk sib isLeft =>
    simp only [List.foldl_cons]
    apply ih
    cases isLeft <;> exact nodeHashV1_hash_size _ _

private theorem addrV1_beq_eq_true (a b : AddressV1) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp only [BEq.beq, instBEqAddressV1.beq, ByteArray.beq, AddressV1.mk.injEq,
    ByteArray.mk.injEq, Array.isEqv_eq_decide]
  simp [Array.ext_iff]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun i hi _ => f i hi⟩,
         fun ⟨h, f⟩ => ⟨h, fun i hi => f i hi (h ▸ hi)⟩⟩

theorem verifyMerkleProofV1_iff (root leaf : AddressV1) (path : MerklePathV1) :
    verifyMerkleProofV1 root leaf path = true ↔
      evalMerklePathV1 (leafHashV1 leaf) path = root :=
  addrV1_beq_eq_true _ _

/-- Single-block guarantee: when both children decode as 64-byte digests,
`nodeHashV1` executes the exact single-compression `hashPair64WithSaltPersonal`. -/
theorem nodeHashV1_single_compression (l r : AddressV1)
    (dl dr : Ix.Crypto.Blake2b512.Digest64)
    (hl : Digest64.ofBytes? l.hash = some dl)
    (hr : Digest64.ofBytes? r.hash = some dr) :
    nodeHashV1 l r =
      ⟨(hashPair64WithSaltPersonal ByteArray.empty DomainTag.ixMrkNode.personal dl dr).toBytes⟩ := by
  unfold nodeHashV1
  simp [hl, hr]

end V1

end Ix.Merkle

end
