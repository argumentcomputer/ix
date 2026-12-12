module
public import Ix.Address
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! Checked `.ixes` parsing and aggregation-tree planning. -/

public section
namespace Ix.Shard

-- Bounds-checked little-endian cursor over a `.ixes` byte buffer. Every read
-- verifies the buffer has enough bytes and returns `.error` on underflow — no
-- `b[p]!` panics on a truncated/malformed manifest.
private abbrev IxesP := StateT (ByteArray × Nat) (Except String)

private def ixesU8 : IxesP UInt8 := do
  let (b, p) ← get
  if h : p < b.size then
    modify (fun _ => (b, p + 1))
    pure b[p]
  else throw "ixes: truncated (expected a byte)"

private def ixesU32 : IxesP UInt32 := do
  let a ← ixesU8; let b ← ixesU8; let c ← ixesU8; let d ← ixesU8
  pure (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24))

private def ixesU64 : IxesP UInt64 := do
  let lo ← ixesU32; let hi ← ixesU32
  pure (lo.toUInt64 ||| (hi.toUInt64 <<< 32))

private def ixesSkip (n : Nat) : IxesP Unit := do
  let (b, p) ← get
  if p + n ≤ b.size then modify (fun _ => (b, p + n)) else throw s!"ixes: truncated (skip {n})"

private def ixesAddr : IxesP Address := do
  let (b, p) ← get
  if p + 32 ≤ b.size then modify (fun _ => (b, p + 32)); pure ⟨b.extract p (p + 32)⟩
  else throw "ixes: truncated (expected a 32-byte address)"

/-- The binary bisection tree stored at the tail of a `.ixes` manifest. Its
leaves are shard ids; internal nodes prescribe the aggregation order that
minimizes how long cross-shard assumptions remain live. -/
inductive AggregationTree where
  | leaf (shard : Nat)
  | node (left right : AggregationTree)
  deriving BEq, Repr, Inhabited

namespace AggregationTree

partial def leaves : AggregationTree → Array Nat
  | .leaf shard => #[shard]
  | .node left right => left.leaves ++ right.leaves

/-- A legacy fallback for manifests written before the optional bisection-tree
tail existed. Leaves remain in ascending shard order. -/
partial def balancedRange (start count : Nat) : AggregationTree :=
  if count ≤ 1 then .leaf start
  else
    let leftCount := count / 2
    .node (balancedRange start leftCount)
      (balancedRange (start + leftCount) (count - leftCount))

/-- One post-order binary aggregation operation. Join child indices always
refer to earlier plan slots, and the final slot is the root. -/
inductive FoldOp where
  | leaf (shard : Nat)
  | join (left right : Nat)
  deriving BEq, Repr

/-- Lower a bisection tree to the slot plan consumed by the binary join host
driver. -/
partial def foldPlan (tree : AggregationTree) : Array FoldOp :=
  (go tree #[]).2
where
  go (node : AggregationTree) (ops : Array FoldOp) : Nat × Array FoldOp :=
    match node with
    | .leaf shard => (ops.size, ops.push (.leaf shard))
    | .node left right =>
      let (leftIdx, ops) := go left ops
      let (rightIdx, ops) := go right ops
      (ops.size, ops.push (.join leftIdx rightIdx))

/-- Drop removed shard leaves, contract unary nodes, and rewrite retained shard
ids to their dense indices in a pruned manifest view. The input tree has
already passed `validateAggregationTree`, so an out-of-range mapping entry is
an internal inconsistency rather than untrusted manifest input. -/
partial def pruneAndRemap (remap : Array (Option Nat)) :
    AggregationTree → Option AggregationTree
  | .leaf shard => (remap[shard]?).join.map .leaf
  | .node left right =>
    match pruneAndRemap remap left, pruneAndRemap remap right with
    | some left, some right => some (.node left right)
    | some tree, none | none, some tree => some tree
    | none, none => none

end AggregationTree

structure IxesManifestView where
  shards : Array (Array Address)
  /-- Original manifest shard id for each (possibly pruned) dense array slot. -/
  shardIds : Array Nat
  aggregationTree : AggregationTree
  /-- Per dense slot, the analytic prover peak (bytes) a previous run measured
  for that shard's executed record — the manifest's trailing measured-peaks
  section — or `0` when it was never measured (planner output, or a manifest
  written before the section existed). -/
  measuredPeakBytes : Array Nat
  /-- Per dense slot, the counted bytes of the shard's claim execution record
  as the aggregate controller last measured it — the manifest's trailing
  measured-records section — or `0` when unmeasured. -/
  measuredRecordBytes : Array Nat
  deriving BEq, Repr

/-- The deepest aggregation tree a manifest may carry, in internal nodes on a
path. A planner tree comes from recursive bisection, so its depth stays far below
this; the bound keeps every recursive walk of a parsed tree shallow. The Rust
reader (`AGG_TREE_MAX_DEPTH`, `crates/ixon/src/shard.rs`) uses the same. -/
def ixesTreeMaxDepth : Nat := 4096

/-- A preorder aggregation tree with at most `depth` internal nodes on any
path. -/
private def ixesAggregationTree : Nat → IxesP AggregationTree
  | 0 => do
    match ← ixesU8 with
    | 0 => pure (.leaf (← ixesU32).toNat)
    | 1 => throw s!"ixes: aggregation tree is deeper than {ixesTreeMaxDepth} levels"
    | tag => throw s!"ixes: invalid aggregation-tree tag {tag.toNat}"
  | depth + 1 => do
    match ← ixesU8 with
    | 0 => pure (.leaf (← ixesU32).toNat)
    | 1 => pure (.node (← ixesAggregationTree depth) (← ixesAggregationTree depth))
    | tag => throw s!"ixes: invalid aggregation-tree tag {tag.toNat}"

private def validateAggregationTree (tree : AggregationTree)
    (numShards : Nat) : Except String Unit := do
  let leaves := tree.leaves
  if leaves.size != numShards then
    throw s!"ixes: aggregation tree has {leaves.size} leaves for {numShards} shards"
  let mut seen : Std.HashSet Nat := {}
  for shard in leaves do
    if shard ≥ numShards then
      throw s!"ixes: aggregation tree leaf {shard} is out of range"
    if seen.contains shard then
      throw s!"ixes: aggregation tree repeats shard {shard}"
    seen := seen.insert shard

/-- Parse every shard's owned block addresses and aggregation tree from a
serialized `.ixes`
    manifest (`ShardManifest::to_bytes`, `src/ix/shard.rs`):
    magic(8) ‖ total_cross_ingress(u128) ‖ num_shards(u32) ‖ per shard
    { id(u32) ‖ heartbeats(u64) ‖ own_size(u64) ‖ cross_ingress(u64) ‖
      assumption_root(u8 tag + 32?) ‖ blocks(u32 len + 32·len) ‖
      foreign_blocks(u32 len + 32·len) }.
    The optional trailing tree uses preorder `leaf(0,id:u32)` /
    `node(1,left,right)` encoding. Legacy manifests with no tree (or an explicit
    zero presence byte) receive a balanced ascending-id fallback. After the tree
    an optional measured-peaks section follows: presence byte, then one `u64`
    analytic prover peak per shard in id order (`0` = unmeasured); absent on
    manifests written before it existed. Then an optional measured-records
    section in the same layout: one `u64` measured execution-record size per
    shard (`0` = unmeasured), written only when a run measured some claim.
    Anything after the last known section is an error. Bounds-checked: a truncated/malformed file yields `.error`,
    never a panic. -/
def parseIxesManifest (bytes : ByteArray) : Except String IxesManifestView :=
  let go : IxesP IxesManifestView := do
    let m0 ← ixesU8; let m1 ← ixesU8; let m2 ← ixesU8; let m3 ← ixesU8
    if !(m0 == 0x49 && m1 == 0x58 && m2 == 0x45 && m3 == 0x53) then
      throw "not an .ixes file (bad magic)"
    ixesSkip 4    -- rest of the 8-byte magic
    ixesSkip 16   -- total_cross_ingress (u128)
    let n ← ixesU32
    if n == 0 then throw "ixes: manifest contains no shards"
    let mut shards : Array (Array Address) := #[]
    for shardIdx in [0:n.toNat] do
      let shardId ← ixesU32
      if shardId.toNat != shardIdx then
        throw s!"ixes: shard entry {shardIdx} has id {shardId.toNat}"
      ixesSkip (8 + 8 + 8)  -- heartbeats + own_size + cross_ingress
      match ← ixesU8 with
      | 0 => pure ()
      | 1 => ixesSkip 32  -- assumption_root present
      | tag => throw s!"ixes: invalid assumption-root presence tag {tag.toNat}"
      let blen ← ixesU32
      let mut blocks : Array Address := #[]
      for _ in [0:blen.toNat] do
        blocks := blocks.push (← ixesAddr)
      ixesSkip ((← ixesU32).toNat * 32)  -- skip foreign_blocks
      shards := shards.push blocks
    let (buffer, position) ← get
    let tree ← if position == buffer.size then
        pure (AggregationTree.balancedRange 0 n.toNat)
      else
        match ← ixesU8 with
        | 0 => pure (AggregationTree.balancedRange 0 n.toNat)
        | 1 => ixesAggregationTree ixesTreeMaxDepth
        | tag => throw s!"ixes: invalid aggregation-tree presence tag {tag.toNat}"
    validateAggregationTree tree n.toNat
    let (buffer, position) ← get
    let measuredPeakBytes ← if position == buffer.size then
        pure (Array.replicate n.toNat 0)
      else
        match ← ixesU8 with
        | 0 => pure (Array.replicate n.toNat 0)
        | 1 => do
          let mut peaks : Array Nat := #[]
          for _ in [0:n.toNat] do
            peaks := peaks.push (← ixesU64).toNat
          pure peaks
        | tag => throw s!"ixes: invalid measured-peaks presence tag {tag.toNat}"
    let (buffer, position) ← get
    let measuredRecordBytes ← if position == buffer.size then
        pure (Array.replicate n.toNat 0)
      else
        match ← ixesU8 with
        | 0 => pure (Array.replicate n.toNat 0)
        | 1 => do
          let mut records : Array Nat := #[]
          for _ in [0:n.toNat] do
            records := records.push (← ixesU64).toNat
          pure records
        | tag => throw s!"ixes: invalid measured-records presence tag {tag.toNat}"
    let (buffer, position) ← get
    if position != buffer.size then
      throw s!"ixes: {buffer.size - position} trailing bytes after the measured-records section"
    pure { shards, shardIds := Array.range n.toNat, aggregationTree := tree,
           measuredPeakBytes, measuredRecordBytes }
  go.run' (bytes, 0)

/-- Backward-compatible shard-only view used by check/prove/verify paths that
do not yet consume the aggregation order. -/
def parseIxesAllShards (bytes : ByteArray) : Except String (Array (Array Address)) :=
  (parseIxesManifest bytes).map (·.shards)

/-! ## Executable DAG-closure checker & soundness proofs (`IX-18`) -/

/-- Inter-shard dependency adjacency list: for each shard `k < numShards`,
    the deduplicated list of distinct shards `j ≠ k` owning a constant
    referenced by `edges` from some constant owned by shard `k`. -/
def shardDepsOf (numShards : Nat) (owned : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) : Array (Array Nat) := Id.run do
  let mut addrToShard : Std.HashMap Address Nat := {}
  for k in [:min numShards owned.size] do
    for a in owned[k]! do
      addrToShard := addrToShard.insert a k
  let mut out : Array (Array Nat) := Array.replicate numShards #[]
  for k in [:min numShards owned.size] do
    let mut seen : Std.HashSet Nat := {}
    let mut deps : Array Nat := #[]
    for a in owned[k]! do
      for e in edges.getD a #[] do
        match addrToShard.get? e with
        | some j =>
          if j != k && j < numShards && !seen.contains j then
            seen := seen.insert j
            deps := deps.push j
        | none => pure ()
    out := out.set! k deps
  return out

/-- Shard-level dependency relation induced by an adjacency list `deps`:
    shard `i` depends on shard `j` when both are in bounds and `j ∈ deps[i]!.toList`. -/
def ShardDepRel (deps : Array (Array Nat)) (i j : Nat) : Prop :=
  i < deps.size ∧ j < deps.size ∧ j ∈ deps[i]!.toList

/-- Non-empty directed path in the shard dependency graph `deps`. -/
inductive ShardDepPath (deps : Array (Array Nat)) : Nat → Nat → Prop
  | single {i j : Nat} : ShardDepRel deps i j → ShardDepPath deps i j
  | step {i j k : Nat} : ShardDepRel deps i j → ShardDepPath deps j k → ShardDepPath deps i k

/-- Decidable rank-certificate check for a shard dependency graph:
    `rank` has one entry per shard and every inter-shard edge `i → j`
    (`j ∈ deps[i]`) points to a valid shard with strictly smaller rank
    (`rank[j]! < rank[i]!`). -/
def isValidShardRank (deps : Array (Array Nat)) (rank : Array Nat) : Bool :=
  decide (rank.size = deps.size) &&
    (List.range deps.size).all fun i =>
      (deps[i]!).toList.all fun j =>
        decide (j < deps.size) && decide (rank[j]! < rank[i]!)

theorem isValidShardRank_sound {deps : Array (Array Nat)} {rank : Array Nat}
    (h : isValidShardRank deps rank = true) :
    rank.size = deps.size ∧
      ∀ i j, ShardDepRel deps i j → rank[j]! < rank[i]! := by
  unfold isValidShardRank at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i j ⟨hi, _, hmem⟩ => ?_⟩
  exact (h.2 i hi j hmem).2

theorem shardDepPath_rank_lt {deps : Array (Array Nat)} {rank : Array Nat}
    (h : isValidShardRank deps rank = true) {i j : Nat}
    (hpath : ShardDepPath deps i j) : rank[j]! < rank[i]! := by
  have hlt := (isValidShardRank_sound h).2
  induction hpath with
  | single hedge => exact hlt _ _ hedge
  | step hedge _ ih => exact Nat.lt_trans ih (hlt _ _ hedge)

theorem shardDepRel_acyclic_of_validRank {deps : Array (Array Nat)} {rank : Array Nat}
    (h : isValidShardRank deps rank = true) (i : Nat) :
    ¬ ShardDepPath deps i i :=
  fun hpath => Nat.lt_irrefl _ (shardDepPath_rank_lt h hpath)

theorem shardDepRel_wellFounded_of_validRank {deps : Array (Array Nat)} {rank : Array Nat}
    (h : isValidShardRank deps rank = true) :
    WellFounded (fun j i => ShardDepRel deps i j) :=
  Subrelation.wf (fun hedge => (isValidShardRank_sound h).2 _ _ hedge)
    (InvImage.wf (fun k => rank[k]!) Nat.lt_wfRel.wf)

/-- Compute the position (rank) of each shard in a topological ordering `order`
    (dependencies before dependents). -/
def shardRanksOfOrder (numShards : Nat) (order : Array Nat) : Array Nat := Id.run do
  let mut rank : Array Nat := Array.replicate numShards numShards
  for pos in [:order.size] do
    let k := order[pos]!
    if k < numShards then
      rank := rank.set! k pos
  return rank

/-- Verify that `order` is a valid topological ordering of `deps`:
    every shard `0 .. deps.size - 1` appears once and every dependency `j` of `i`
    has strictly smaller rank than `i`. -/
def isValidShardTopoOrder (deps : Array (Array Nat)) (order : Array Nat) : Bool :=
  if order.size != deps.size then false
  else
    let seen := order.foldl (init := Array.replicate deps.size false) fun s k =>
      if k < deps.size then s.set! k true else s
    seen.all id && isValidShardRank deps (shardRanksOfOrder deps.size order)

theorem isValidShardTopoOrder_validRank {deps : Array (Array Nat)} {order : Array Nat}
    (h : isValidShardTopoOrder deps order = true) :
    isValidShardRank deps (shardRanksOfOrder deps.size order) = true := by
  unfold isValidShardTopoOrder at h
  split at h
  · cases h
  · exact (Bool.and_eq_true _ _ |>.mp h).2

/-- Total Kahn topological sort over the shard dependency graph `deps` (where
    `deps[i]` lists the shards that shard `i` depends on). Returns `some order`
    (dependencies before dependents) verified by `isValidShardTopoOrder`, or
    `none` when the inter-shard dependency graph contains a cycle. -/
def findShardTopoOrder (deps : Array (Array Nat)) : Option (Array Nat) :=
  let order := Id.run do
    let n := deps.size
    let mut indeg : Array Nat := Array.replicate n 0
    let mut revAdj : Array (Array Nat) := Array.replicate n #[]
    for i in [:n] do
      let mut deg := 0
      for j in deps[i]! do
        if j < n then
          deg := deg + 1
          revAdj := revAdj.modify j (·.push i)
      indeg := indeg.set! i deg
    let mut queue : Array Nat := #[]
    for i in [:n] do
      if indeg[i]! == 0 then
        queue := queue.push i
    let mut out : Array Nat := Array.mkEmpty n
    let mut head : Nat := 0
    for _ in [:n] do
      if head < queue.size then
        let u := queue[head]!
        head := head + 1
        out := out.push u
        for v in revAdj[u]! do
          let d := indeg[v]! - 1
          indeg := indeg.set! v d
          if d == 0 then
            queue := queue.push v
    return out
  if isValidShardTopoOrder deps order then some order else none

theorem findShardTopoOrder_valid {deps : Array (Array Nat)} {order : Array Nat}
    (h : findShardTopoOrder deps = some order) :
    isValidShardTopoOrder deps order = true := by
  unfold findShardTopoOrder at h
  dsimp only at h
  split at h
  · rename_i hok
    cases h
    exact hok
  · cases h

theorem findShardTopoOrder_acyclic {deps : Array (Array Nat)} {order : Array Nat}
    (h : findShardTopoOrder deps = some order) (i : Nat) :
    ¬ ShardDepPath deps i i :=
  shardDepRel_acyclic_of_validRank
    (isValidShardTopoOrder_validRank (findShardTopoOrder_valid h)) i

theorem findShardTopoOrder_wellFounded {deps : Array (Array Nat)} {order : Array Nat}
    (h : findShardTopoOrder deps = some order) :
    WellFounded (fun j i => ShardDepRel deps i j) :=
  shardDepRel_wellFounded_of_validRank
    (isValidShardTopoOrder_validRank (findShardTopoOrder_valid h))

/-- Executable DAG-closure gate for a shard partition given its `owned` constant
    lists and environment closure edge map: succeeds iff `findShardTopoOrder`
    produces a verified topological ordering of the inter-shard dependency graph. -/
def shardPartitionDagOk (numShards : Nat) (owned : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) : Bool :=
  (findShardTopoOrder (shardDepsOf numShards owned edges)).isSome

theorem shardPartitionDagOk_acyclic {numShards : Nat} {owned : Array (Array Address)}
    {edges : Std.HashMap Address (Array Address)}
    (h : shardPartitionDagOk numShards owned edges = true) (i : Nat) :
    ¬ ShardDepPath (shardDepsOf numShards owned edges) i i := by
  unfold shardPartitionDagOk at h
  cases hf : findShardTopoOrder (shardDepsOf numShards owned edges) with
  | none => rw [hf] at h; cases h
  | some order => exact findShardTopoOrder_acyclic hf i

end Ix.Shard
end
