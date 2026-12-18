module

public import Ix.AssumptionTree
public import Ix.ClaimContext
public import Ix.IxVM.ClaimSeeds
public import Ix.Merkle
public import Ix.Shard.Manifest

set_option autoImplicit false

/-! # Pure verified `CheckEnv` coverage

Computes, without `IO`, `partial`, or `unsafe`, the exact partition of an
`Ixon.Env`'s stored constants into:

1. `covered`: constants included in a `CheckEnv` claim's subject tree
   (matching `IxVM.ClaimHarness.claimableConstsWithInert`, in strictly ascending
   byte-lexical order, deduplicated);
2. `excluded`: every remaining constant paired with its `ExclReason`
   (in strictly ascending address order, deduplicated).

Also constructs the exact `Ix.AssumptionTree` committed to by `root`—either the
canonical sorted, zero-padded Merkle tree (when no `.ixes` manifest is given,
matching `Ix.AssumptionTree.canonical` and `Ix.AssumptionTree.root`) or the
manifest's flat/structural fold tree at threshold `structuralAbove` (matching
`Aggr.Reference.expectedFromManifest` and `Aggr.Reference.schedulePlan`, using
the same `Ix.Merkle.leafHash`, `Ix.Merkle.nodeHash`, and `Ix.Merkle.zeroAddress`
primitives).

The total `treeRoot`, `treeLeaves`, `canonicalTree`, `aggTreeLeaves`, and
`pruneAggTree` helpers mirror the `partial` host helpers in `Ix.AssumptionTree`
and `Ix.Shard.Manifest` verbatim with explicit structural/measure termination so
`Ix.Cert.Aggr.CoverageProof` can reason about the executed function directly.

Safe, non-inert user axioms (`Ix.ClaimContext.userAxioms`) remain in `covered`
because `IxVM.ClaimHarness.claimableConstsWithInert` retains them as `CheckEnv`
subjects (they are committed separately in `ClaimContext.axioms`). They are
reported in `CoverageReport.userAxioms` without altering `CheckEnv` digests.
-/

@[expose] public section

namespace Aggr

/-! ## Byte-lexical address ordering and canonical deduplication -/

/-- Lexicographic byte comparison starting at index `i`, agreeing with
`Ord Address` (`compare a.hash.data.toList b.hash.data.toList`) and
`Address.cmpBytes` without allocating intermediate byte lists. -/
def cmpBytesAt (x y : ByteArray) (i : Nat) : Ordering :=
  if hx : i < x.size then
    if hy : i < y.size then
      let xi := x.data[i]
      let yi := y.data[i]
      if xi < yi then .lt
      else if yi < xi then .gt
      else cmpBytesAt x y (i + 1)
    else .gt
  else
    if i < y.size then .lt else .eq
termination_by x.size - i

/-- Total lexicographic byte comparison on `Address`. -/
@[inline] def cmpAddr (a b : Address) : Ordering :=
  cmpBytesAt a.hash b.hash 0

/-- Total non-strict byte-lexical order on `Address` (`a ≤ b`). -/
@[inline] def addrLe (a b : Address) : Bool :=
  cmpAddr a b != .gt

/-- Strict byte-lexical order on `Address` (`a < b`). -/
@[inline] def addrLt (a b : Address) : Bool :=
  cmpAddr a b == .lt

/-- Tail-recursive adjacent deduplication of an already-sorted address list. -/
def dedupSortedAux : List Address → List Address → List Address
  | [], acc => acc.reverse
  | a :: rest, [] => dedupSortedAux rest [a]
  | a :: rest, b :: bs =>
    if a == b then dedupSortedAux rest (b :: bs)
    else dedupSortedAux rest (a :: b :: bs)

/-- Deduplicate adjacent equal entries in a sorted address list. -/
def dedupSorted (xs : List Address) : List Address :=
  dedupSortedAux xs []

/-- Sort a list of addresses into strictly ascending byte-lexical order and remove
duplicates. -/
def sortDedupList (xs : List Address) : List Address :=
  dedupSorted (xs.mergeSort addrLe)

/-- Sort an array of addresses into strictly ascending byte-lexical order and
remove duplicates. -/
def sortDedupAddrs (xs : Array Address) : Array Address :=
  (sortDedupList xs.toList).toArray

/-- Sort key-value entries into non-decreasing byte-lexical order by `Address`. -/
def sortEntriesByAddr {α : Type} (xs : List (Address × α)) : List (Address × α) :=
  xs.mergeSort fun x y => addrLe x.1 y.1

/-! ## Total `Ix.AssumptionTree` hashing and canonical construction -/

/-- Compute the Merkle root of an `Ix.AssumptionTree` using the exact same
`Ix.Merkle` primitives and grammar as `Ix.AssumptionTree.root`. -/
def treeRoot : Ix.AssumptionTree → Address
  | .leaf addr => Ix.Merkle.leafHash addr
  | .padding => Ix.Merkle.zeroAddress
  | .node l r => Ix.Merkle.nodeHash (treeRoot l) (treeRoot r)

/-- Accumulator-passing in-order traversal of real leaves (skipping `padding`). -/
def treeLeavesAux : Ix.AssumptionTree → List Address → List Address
  | .leaf addr, acc => addr :: acc
  | .padding, acc => acc
  | .node l r, acc => treeLeavesAux l (treeLeavesAux r acc)

/-- In-order list of real leaves of `t` (skipping `padding`). -/
def treeLeaves (t : Ix.AssumptionTree) : List Address :=
  treeLeavesAux t []

/-- Tail-recursive pairing of adjacent nodes at one Merkle level, padding an odd
trailing node on the right with `Ix.AssumptionTree.padding`. -/
def pairTreesAux : List Ix.AssumptionTree → List Ix.AssumptionTree → List Ix.AssumptionTree
  | [], acc => acc.reverse
  | [a], acc => (.node a .padding :: acc).reverse
  | a :: b :: rest, acc => pairTreesAux rest (.node a b :: acc)

/-- Pair adjacent subtrees at one Merkle level, padding an odd trailing node with
`Ix.AssumptionTree.padding`. -/
def pairTrees (xs : List Ix.AssumptionTree) : List Ix.AssumptionTree :=
  pairTreesAux xs []

/-- Length formula for `pairTreesAux`, establishing termination of `reduceTrees`. -/
theorem pairTreesAux_length (xs acc : List Ix.AssumptionTree) :
    (pairTreesAux xs acc).length = acc.length + (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [pairTreesAux]
  | [a] => simp [pairTreesAux]
  | a :: b :: rest =>
    rw [pairTreesAux, pairTreesAux_length rest]
    simp only [List.length_cons]
    omega

/-- Repeatedly pair subtrees until a single root remains, returning `none` for
an empty level. Matches `Ix.AssumptionTree.canonical.reduce`. -/
def reduceTrees : List Ix.AssumptionTree → Option Ix.AssumptionTree
  | [] => none
  | [t] => some t
  | a :: b :: rest => reduceTrees (pairTrees (a :: b :: rest))
termination_by xs => xs.length
decreasing_by
  simp only [pairTrees, pairTreesAux_length, List.length_cons, List.length_nil]
  omega

/-- Build the canonical padded `Ix.AssumptionTree` over an already-sorted,
deduplicated address list. Returns `none` iff the list is empty. -/
def canonicalTreeOfSorted (sorted : List Address) : Option Ix.AssumptionTree :=
  reduceTrees (sorted.map .leaf)

/-- Build the canonical sorted, deduplicated, zero-padded `Ix.AssumptionTree`
over `leaves`. Matches `Ix.AssumptionTree.canonical`. -/
def canonicalTree (leaves : Array Address) : Option Ix.AssumptionTree :=
  canonicalTreeOfSorted (sortDedupList leaves.toList)

/-- Canonical Merkle root over `leaves` (`none` iff `leaves` is empty). -/
def canonicalRoot (leaves : Array Address) : Option Address :=
  (canonicalTree leaves).map treeRoot

/-! ## Exclusion classification -/

/-- Classification of why a constant stored in an `Ixon.Env` is excluded from a
`CheckEnv` claim's subject tree, matching `IxVM.ClaimHarness.claimableConstsWithInert`,
`Ixon.Env.outsideLogicAt`, and `Ix.Cli.FormalAggregate.expectedClaimForVerify`.

Safe, non-inert user axioms (`Ix.ClaimContext.userAxioms`) remain in the
covered subject set (they enter `ClaimContext.axioms` instead) and are surfaced
separately in `CoverageReport.userAxioms`. -/
inductive ExclReason where
  /-- Record is outside Lean's logic because of an `unsafe` declaration
  (unsafe `def`/`opaque`, recursor, axiom, or mutual block with an unsafe member). -/
  | unsafeConst
  /-- Record is outside Lean's logic because of a `partial` definition
  (non-unsafe partial `def`, or mutual block with no unsafe member and a partial `def`). -/
  | partialConst
  /-- Projection record whose owning block `block` is outside Lean's logic. -/
  | outsideLogicBlock (block : Address)
  /-- Axiom bound by the environment's role binding to `Ix.Kernel.Role.sorryAx`. -/
  | inertSorryAx
  /-- Axiom bound by the environment's role binding to an inert compiler-trust
  role (`trustCompiler`, `ofReduceBool`, or `ofReduceNat`). -/
  | compilerTrustRole (role : Ix.Kernel.Role)
  /-- Safe unbound axiom whose named entries are all Lean 4 native-evaluation
  auxiliary axioms (`Ix.ClaimContext.nativeEvalAxiomAddrs`). -/
  | nativeEvalAxiom
  /-- Constant belonging to `inert` (transitively reaching an inert root along
  claim-walk edges in `IxVM.ClaimHarness.inertUsers`) without being an inert root. -/
  | inertTransitive
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Short human-readable label for an exclusion reason. -/
def ExclReason.label : ExclReason → String
  | .unsafeConst => "unsafe"
  | .partialConst => "partial"
  | .outsideLogicBlock block => s!"projection of outside-logic block {block}"
  | .inertSorryAx => "inert role (sorryAx)"
  | .compilerTrustRole role => s!"inert compiler-trust role ({role.leanName})"
  | .nativeEvalAxiom => "native-evaluation auxiliary axiom"
  | .inertTransitive => "uses inert axiom transitively"

/-- Whether `d` is marked `unsafe` (and not a theorem, matching `Ixon.Definition.outsideLogic`). -/
def isUnsafeDefn (d : Ixon.Definition) : Bool :=
  match d.kind with
  | .defn | .opaq => d.safety == .unsaf
  | .thm => false

/-- Whether a mutual-block member is `unsafe`. -/
def isUnsafeMutConst : Ixon.MutConst → Bool
  | .defn d => isUnsafeDefn d
  | .indc i => i.isUnsafe || i.ctors.any (·.isUnsafe)
  | .recr r => r.isUnsafe

/-- Whether `c` is itself `unsafe` (as opposed to `partial`-only) among records
with `c.outsideLogic = true`. -/
def isUnsafeConst (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn d => isUnsafeDefn d
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms => ms.any isUnsafeMutConst
  | _ => false

/-- Map from each address bound to an inert role in `env`'s role binding (falling
back to the default table when `env.roleBinding` is `none`, matching
`IxVM.ClaimHarness.inertRoleAddrs`) to the first inert role bound to it. -/
def inertRoleMap (env : Ixon.Env) : Std.HashMap Address Ix.Kernel.Role :=
  let bytes := match env.roleBinding with
    | some b => some b.bytes
    | none => Ix.Kernel.Reader.defaultTableBytes.toOption
  match bytes.bind Ix.Kernel.RoleTable.ofBytes with
  | none => {}
  | some t => t.bound.foldl (fun m (r, a) =>
      if r.inert && !m.contains a then m.insert a r else m) {}

/-- Classify a decoded constant `(addr, c)` into `some reason` if it is excluded
from the `CheckEnv` subject set, or `none` if it is covered. -/
def classifyConst (inertRoles : Std.HashMap Address Ix.Kernel.Role)
    (nativeAddrs inert aside : Std.HashSet Address)
    (addr : Address) (c : Ixon.Constant) : Option ExclReason :=
  if c.outsideLogic then
    some (if isUnsafeConst c then .unsafeConst else .partialConst)
  else
    let owner := c.ownerAt addr
    if aside.contains owner then
      some (.outsideLogicBlock owner)
    else if inert.contains addr then
      match inertRoles.get? addr with
      | some .sorryAx => some .inertSorryAx
      | some role => some (.compilerTrustRole role)
      | none =>
        if nativeAddrs.contains addr then some .nativeEvalAxiom
        else some .inertTransitive
    else
      none

/-- Decidable check that `reason` validly justifies excluding `addr` from the
`CheckEnv` subject set of `env` under the inert-user set `inert`. -/
def ExclReason.isValid (env : Ixon.Env) (inert : Std.HashSet Address)
    (addr : Address) (reason : ExclReason) : Bool :=
  match env.getConst? addr with
  | none => false
  | some c =>
    match reason with
    | .unsafeConst => isUnsafeConst c
    | .partialConst => c.outsideLogic && !isUnsafeConst c
    | .outsideLogicBlock block =>
      !c.outsideLogic && c.ownerAt addr == block && block != addr &&
        match env.getConst? block with
        | some b => b.outsideLogic
        | none => false
    | .inertSorryAx =>
      inert.contains addr && (inertRoleMap env).get? addr == some .sorryAx
    | .compilerTrustRole role =>
      inert.contains addr && role.inert && role != .sorryAx &&
        (inertRoleMap env).get? addr == some role
    | .nativeEvalAxiom =>
      inert.contains addr && ((inertRoleMap env).get? addr).isNone &&
        (Ix.ClaimContext.nativeEvalAxiomAddrs env).contains addr
    | .inertTransitive =>
      inert.contains addr && ((inertRoleMap env).get? addr).isNone &&
        !(Ix.ClaimContext.nativeEvalAxiomAddrs env).contains addr

/-- Proposition asserting that `reason` validly justifies excluding `addr` from
the `CheckEnv` subject set of `env` under `inert`. -/
def ExclReason.Valid (env : Ixon.Env) (inert : Std.HashSet Address)
    (addr : Address) (reason : ExclReason) : Prop :=
  reason.isValid env inert addr = true

/-! ## Errors, summary, and report -/

/-- Fail-closed error returned by `coverage` / `coverageWithInert`. -/
inductive CoverageError where
  /-- A constant stored in `env.consts` failed decoding within `Ixon.loadMaxDepth`. -/
  | unparsedConst (addr : Address)
  /-- No claimable constants remain after exclusions (a `CheckEnv` subject tree
  must have at least one leaf). -/
  | emptyCovered
  /-- The manifest's aggregation tree leaf count does not match `view.shards.size`. -/
  | manifestShardCountMismatch (expected actual : Nat)
  /-- A leaf of the manifest's aggregation tree names a shard index `≥ numShards`. -/
  | manifestShardOutOfRange (shard numShards : Nat)
  /-- A shard index appears more than once in the manifest's aggregation tree. -/
  | manifestDuplicateShard (shard : Nat)
  /-- A shard index in `0 .. numShards - 1` is absent from the aggregation tree. -/
  | manifestMissingShard (shard numShards : Nat)
  /-- A check-schedule block is listed twice in `view.shards` (within one shard
  or across two shards). -/
  | manifestDuplicateBlock (block : Address) (firstShard secondShard : Nat)
  /-- A claimable constant's owning block is not listed in any manifest shard. -/
  | manifestUncoveredConst (addr block : Address)
  /-- Pruning empty shards left an empty aggregation tree despite non-empty coverage. -/
  | manifestEmptyAfterPrune
  deriving BEq, DecidableEq, Repr

/-- Exact counts summarizing a `CoverageReport`. -/
structure CoverageSummary where
  totalConsts : Nat
  coveredCount : Nat
  excludedCount : Nat
  unsafeCount : Nat
  partialCount : Nat
  outsideLogicBlockCount : Nat
  inertSorryAxCount : Nat
  compilerTrustRoleCount : Nat
  nativeEvalAxiomCount : Nat
  inertTransitiveCount : Nat
  userAxiomCount : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure coverage report for a `CheckEnv` claim over an `Ixon.Env`. -/
structure CoverageReport where
  /-- Claimable constant addresses in strictly ascending byte-lexical order
  (deduplicated), matching `IxVM.ClaimHarness.claimableConstsWithInert`. -/
  covered : Array Address
  /-- Excluded environment constants paired with their classification reason, in
  strictly ascending byte-lexical address order (deduplicated). -/
  excluded : Array (Address × ExclReason)
  /-- Subject `Ix.AssumptionTree` committed to by `root`: canonical when no
  manifest is supplied, or the manifest's flat/structural fold tree otherwise. -/
  tree : Ix.AssumptionTree
  /-- Subject Merkle root (`treeRoot tree`), matching the `CheckEnv` claim's root. -/
  root : Address
  /-- Safe unbound non-native user axioms (`Ix.ClaimContext.userAxioms env`),
  sorted and deduplicated for audit visibility. -/
  userAxioms : Array Address
  /-- Summary counts matching `covered`, `excluded`, and `userAxioms`. -/
  summary : CoverageSummary
  deriving BEq, Repr

/-- Check whether `rep.root` equals `expectedRoot`. -/
def coverageMatchesRoot (rep : CoverageReport) (expectedRoot : Address) : Bool :=
  rep.root == expectedRoot

/-! ## Manifest validation and subject-tree folding -/

/-- Accumulator-passing left-to-right shard indices of an `Ix.Shard.AggregationTree`. -/
def aggTreeLeavesAux : Ix.Shard.AggregationTree → List Nat → List Nat
  | .leaf shard, acc => shard :: acc
  | .node l r, acc => aggTreeLeavesAux l (aggTreeLeavesAux r acc)

/-- Left-to-right shard indices at the leaves of an `Ix.Shard.AggregationTree`. -/
def aggTreeLeaves (t : Ix.Shard.AggregationTree) : List Nat :=
  aggTreeLeavesAux t []

/-- Insert one shard's block addresses into `m`, failing closed on duplicates. -/
def insertShardBlocks (shardIdx : Nat) :
    List Address → Std.HashMap Address Nat → Except CoverageError (Std.HashMap Address Nat)
  | [], m => .ok m
  | blk :: rest, m =>
    match m.get? blk with
    | some prev => .error (.manifestDuplicateBlock blk prev shardIdx)
    | none => insertShardBlocks shardIdx rest (m.insert blk shardIdx)

/-- Build the block-to-shard map starting at shard index `k`. -/
def buildBlockIndexAux (shards : Array (Array Address)) (k : Nat)
    (m : Std.HashMap Address Nat) : Except CoverageError (Std.HashMap Address Nat) :=
  if h : k < shards.size then
    match insertShardBlocks k shards[k].toList m with
    | .error e => .error e
    | .ok m' => buildBlockIndexAux shards (k + 1) m'
  else .ok m
termination_by shards.size - k

/-- Build the injective map from check-schedule block address to owning shard
index, failing closed if any block is listed more than once. -/
def buildBlockIndex (shards : Array (Array Address)) :
    Except CoverageError (Std.HashMap Address Nat) :=
  buildBlockIndexAux shards 0 {}

/-- Verify that every shard index in `leaves` is `< numShards` and distinct. -/
def checkAggLeaves (numShards : Nat) :
    List Nat → Std.HashSet Nat → Except CoverageError (Std.HashSet Nat)
  | [], seen => .ok seen
  | s :: rest, seen =>
    if s < numShards then
      if seen.contains s then .error (.manifestDuplicateShard s)
      else checkAggLeaves numShards rest (seen.insert s)
    else .error (.manifestShardOutOfRange s numShards)

/-- Return the smallest `i` with `k ≤ i < numShards` missing from `seen`, if any. -/
def checkAllShardsSeen (numShards : Nat) (seen : Std.HashSet Nat) (k : Nat) : Option Nat :=
  if k < numShards then
    if seen.contains k then checkAllShardsSeen numShards seen (k + 1)
    else some k
  else none
termination_by numShards - k

/-- Validate that `tree`'s leaves form a bijection with `0 .. numShards - 1`. -/
def validateAggTree (tree : Ix.Shard.AggregationTree) (numShards : Nat) :
    Except CoverageError Unit := do
  let leaves := aggTreeLeaves tree
  if leaves.length != numShards then
    throw (.manifestShardCountMismatch numShards leaves.length)
  let seen ← checkAggLeaves numShards leaves {}
  match checkAllShardsSeen numShards seen 0 with
  | some missing => throw (.manifestMissingShard missing numShards)
  | none => pure ()

/-- Assign each `(addr, owner)` pair to the shard owning `owner`, failing closed
if any claimable constant's owning block is absent from `blockToShard`. -/
def assignCoveredToShards (blockToShard : Std.HashMap Address Nat) :
    List (Address × Address) → Array (List Address) → Except CoverageError (Array (List Address))
  | [], owned => .ok owned
  | (addr, owner) :: rest, owned =>
    match blockToShard.get? owner with
    | none => .error (.manifestUncoveredConst addr owner)
    | some k => assignCoveredToShards blockToShard rest (owned.modify k (addr :: ·))

/-- Drop shard leaves failing `keep` and contract unary nodes. Matches
`Ix.Shard.AggregationTree.pruneAndRemap` without reindexing retained shards. -/
def pruneAggTree (keep : Nat → Bool) :
    Ix.Shard.AggregationTree → Option Ix.Shard.AggregationTree
  | .leaf s => if keep s then some (.leaf s) else none
  | .node l r =>
    match pruneAggTree keep l, pruneAggTree keep r with
    | some l', some r' => some (.node l' r')
    | some t, none | none, some t => some t
    | none, none => none

/-- Fold a pruned aggregation tree into its subject `Ix.AssumptionTree` and
leaf count, matching `Aggr.Reference.expectedSlotsFromManifest` and
`Aggr.Reference.schedulePlan`: joins are structural (`AssumptionTree.node`)
when the combined count strictly exceeds `structuralAbove`, and flat
(`canonicalTreeOfSorted`) otherwise. -/
def foldAggTree (owned : Array (List Address)) (structuralAbove : Nat) :
    Ix.Shard.AggregationTree → Except CoverageError (Ix.AssumptionTree × Nat)
  | .leaf s =>
    let xs := owned.getD s []
    match canonicalTreeOfSorted xs with
    | none => .error .manifestEmptyAfterPrune
    | some t => .ok (t, xs.length)
  | .node l r => do
    let (tl, nl) ← foldAggTree owned structuralAbove l
    let (tr, nr) ← foldAggTree owned structuralAbove r
    let count := nl + nr
    if count > structuralAbove then
      pure (.node tl tr, count)
    else
      let merged := sortDedupList (treeLeaves tl ++ treeLeaves tr)
      match canonicalTreeOfSorted merged with
      | none => .error .manifestEmptyAfterPrune
      | some t => pure (t, count)

/-- Validate `view` and build the flat/structural subject tree over
`rawCovered` (each element paired with its owning check-schedule block). -/
def buildManifestTree (view : Ix.Shard.IxesManifestView) (structuralAbove : Nat)
    (rawCovered : List (Address × Address)) : Except CoverageError Ix.AssumptionTree := do
  let blockToShard ← buildBlockIndex view.shards
  validateAggTree view.aggregationTree view.shards.size
  let ownedRaw ← assignCoveredToShards blockToShard rawCovered
    (Array.replicate view.shards.size [])
  let owned := ownedRaw.map sortDedupList
  let some pruned := pruneAggTree (fun s => !(owned.getD s []).isEmpty) view.aggregationTree
    | throw .manifestEmptyAfterPrune
  let (tree, _) ← foldAggTree owned structuralAbove pruned
  pure tree

/-- Expected subject `Ix.AssumptionTree` over `covered` for `(env, manifest?,
structuralAbove)`: the canonical tree when `manifest? = none`, or the manifest's
flat/structural fold tree otherwise. -/
def subjectTreeFor (env : Ixon.Env) (manifest? : Option Ix.Shard.IxesManifestView)
    (structuralAbove : Nat) (covered : Array Address) :
    Except CoverageError Ix.AssumptionTree :=
  match manifest? with
  | none =>
    match canonicalTree covered with
    | none => .error .emptyCovered
    | some t => .ok t
  | some view =>
    if covered.isEmpty then .error .emptyCovered
    else
      let pairs := covered.toList.map fun a =>
        match env.getConst? a with
        | some c => (a, c.ownerAt a)
        | none => (a, a)
      buildManifestTree view structuralAbove pairs

/-! ## Environment coverage computation -/

/-- Decode all entries within `Ixon.loadMaxDepth` (failing closed on the first
unparseable record) while collecting the addresses of records with
`Constant.outsideLogic = true`. -/
def decodeAndCollectOutside :
    List (Address × Ixon.LazyConstant) →
    List (Address × Ixon.Constant) →
    Std.HashSet Address →
    Except CoverageError (List (Address × Ixon.Constant) × Std.HashSet Address)
  | [], acc, aside => .ok (acc.reverse, aside)
  | (addr, lc) :: rest, acc, aside =>
    match lc.getWithin? Ixon.loadMaxDepth with
    | none => .error (.unparsedConst addr)
    | some c =>
      let aside' := if c.outsideLogic then aside.insert addr else aside
      decodeAndCollectOutside rest ((addr, c) :: acc) aside'

/-- Partition decoded constants into covered `(addr, owner)` pairs and excluded
`(addr, reason)` pairs using `classifyConst`. -/
def partitionConsts (inertRoles : Std.HashMap Address Ix.Kernel.Role)
    (nativeAddrs inert aside : Std.HashSet Address) :
    List (Address × Ixon.Constant) →
    List (Address × Address) →
    List (Address × ExclReason) →
    List (Address × Address) × List (Address × ExclReason)
  | [], cov, excl => (cov.reverse, excl.reverse)
  | (addr, c) :: rest, cov, excl =>
    match classifyConst inertRoles nativeAddrs inert aside addr c with
    | some reason =>
      partitionConsts inertRoles nativeAddrs inert aside rest cov ((addr, reason) :: excl)
    | none =>
      partitionConsts inertRoles nativeAddrs inert aside rest ((addr, c.ownerAt addr) :: cov) excl

/-- Increment the counter in `s` corresponding to a single `ExclReason`. -/
def addExclCount (s : CoverageSummary) : ExclReason → CoverageSummary
  | .unsafeConst => { s with unsafeCount := s.unsafeCount + 1 }
  | .partialConst => { s with partialCount := s.partialCount + 1 }
  | .outsideLogicBlock _ => { s with outsideLogicBlockCount := s.outsideLogicBlockCount + 1 }
  | .inertSorryAx => { s with inertSorryAxCount := s.inertSorryAxCount + 1 }
  | .compilerTrustRole _ => { s with compilerTrustRoleCount := s.compilerTrustRoleCount + 1 }
  | .nativeEvalAxiom => { s with nativeEvalAxiomCount := s.nativeEvalAxiomCount + 1 }
  | .inertTransitive => { s with inertTransitiveCount := s.inertTransitiveCount + 1 }

/-- Tally summary counts for a coverage partition. -/
def computeSummary (totalConsts coveredCount : Nat)
    (excluded : List (Address × ExclReason)) (userAxiomCount : Nat) : CoverageSummary :=
  let base : CoverageSummary := {
    totalConsts
    coveredCount
    excludedCount := excluded.length
    unsafeCount := 0
    partialCount := 0
    outsideLogicBlockCount := 0
    inertSorryAxCount := 0
    compilerTrustRoleCount := 0
    nativeEvalAxiomCount := 0
    inertTransitiveCount := 0
    userAxiomCount
  }
  excluded.foldl (fun s (_, why) => addExclCount s why) base

/-- Compute the `CheckEnv` coverage report for `env` reusing a precomputed
`inert` set (typically `IxVM.ClaimHarness.inertUsers env`, matching
`Ix.Cli.FormalAggregate.expectedClaimForVerify`).

`structuralAbove` defaults to `0` (matching `Aggr.defaultStructuralAbove`). -/
def coverageWithInert (env : Ixon.Env) (inert : Std.HashSet Address)
    (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except CoverageError CoverageReport := do
  let (decoded, aside) ← decodeAndCollectOutside env.consts.toList [] {}
  let inertRoles := inertRoleMap env
  let nativeAddrs := Ix.ClaimContext.nativeEvalAxiomAddrs env
  let (rawCovered, rawExcluded) :=
    partitionConsts inertRoles nativeAddrs inert aside decoded [] []
  let covList := sortDedupList (rawCovered.map Prod.fst)
  if covList.isEmpty then
    throw .emptyCovered
  let tree ← match manifest? with
    | none =>
      match canonicalTreeOfSorted covList with
      | none => throw .emptyCovered
      | some t => pure t
    | some view => buildManifestTree view structuralAbove rawCovered
  let exclList := sortEntriesByAddr rawExcluded
  let userAxioms := sortDedupAddrs (Ix.ClaimContext.userAxioms env)
  let covered := covList.toArray
  let summary := computeSummary env.consts.size covered.size exclList userAxioms.size
  pure {
    covered
    excluded := exclList.toArray
    tree
    root := treeRoot tree
    userAxioms
    summary
  }

/-- Compute the `CheckEnv` coverage report for `env` using
`IxVM.ClaimHarness.inertUsers env`.

`structuralAbove` defaults to `0` (matching `Aggr.defaultStructuralAbove`). -/
def coverage (env : Ixon.Env)
    (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except CoverageError CoverageReport :=
  coverageWithInert env (IxVM.ClaimHarness.inertUsers env) manifest? structuralAbove

end Aggr

end
