module

public import Ix.Aggr.Coverage
public import Ix.Cli.ClaimPolicy
public import Ix.Shard.Manifest

set_option autoImplicit false

/-! # Pure off-circuit partition and aggregate-root verification verdicts

Total, `IO`-free decision procedures (no `partial`, no `unsafe`, no `repeat` loops,
and no Mathlib or `IxVM_A` imports) mirroring the post-decode partition and claim-set
checks executed by `ix verify --ixe --ixes` (`Ix.Cli.FormalAiur.verifyWith`) and
`ix verify --aggregate --ixe [--ixes]` (`Ix.Cli.FormalAggregate.expectedClaimForVerify`
and `Ix.Cli.FormalAggregate.verify`):

* `checkAggregateRootWithInertPure` / `checkAggregateRootPure` /
  `checkAggregateRootForEnvPure`: recompute `Aggr.coverageWithInert` / `Aggr.coverage`
  on an environment and verify that the submitted root claim equals
  `.checkEnv envCtx rep.root none`.
* `partitionOwnedWithInertPure` / `checkShardDagWithInertPure` / `checkShardDagPure`:
  check manifest block disjointness, zero unparsed constants within `Ixon.loadMaxDepth`,
  non-empty claimable coverage, complete assignment of every claimable constant to a
  unique shard, `Ix.Shard.findShardTopoOrder` over `Ix.Shard.shardDepsOf`, and strict
  topological discharge of every in-environment inter-shard edge.
* `checkPartitionClaimCoverageWithInertPure` / `checkPartitionClaimCoveragePure`:
  bridge prepared shard `CheckEnv` claims (carrying their explicit `owned` and `asm`
  leaf arrays) to `Aggr.coverageWithInert` / `Aggr.coverage`, checking canonical
  owned/assumption Merkle roots, a single shared `ClaimContext`, duplicate-free claims
  and owners, exact coverage of `rep.covered`, and strict topological discharge of every
  assumed leaf with no self-assumption or cycle.
* `checkPartitionProofSetPure`: mirror the post-decode shard-proof loop of
  `Ix.Cli.FormalAiur.verifyWith` — non-empty duplicate-free `expected`, every submitted
  proof claim in `expected`, no duplicate submissions, rejection of legacy compressed
  proofs, rejection of shrunk `IXSTARK6` proofs when `deferOutput && expected.size > 1`,
  optional explicit `--binding-proof` pairing, cryptographic verification flag,
  `ClaimPolicy.admitPure` with `assumptionsDischarged := deferOutput`, and full coverage
  of `expected`.
* `checkPartitionCoverageWithInertPure` / `checkPartitionCoveragePure`: combine
  `checkPartitionClaimCoverageWithInertPure` and `checkPartitionProofSetPure` for a
  full-partition (`shard = none`, `deferOutput = true`) verification run.

## Scope notes

* These functions are slightly stricter (fail-closed) than `Ix.Shard.shardsCover`
  alone: `checkShardDagWithInertPure` rejects any dependency edge into `env.consts`
  that is owned by no shard, and `checkPartitionProofSetPure` rejects duplicate claims
  in `expected`.
* `Ix.Cli.FormalAiur.verifyWith` currently loads `--ixe` inputs via
  `Ixon.deEnvVerifiedLazy` + `IxVM.ClaimHarness.withDefaultRoleBinding` rather than
  `Ix.Cli.FormalAggregate`'s `Ixon.deEnvVerifiedForVerify` +
  `IxVM.ClaimHarness.withDefaultRoleBindingVerify`. Callers wiring this module into
  `FormalAiur.verifyWith` should also align environment loading to the verify-only
  helpers.
* Soundness theorems live in `Ix.Cert.Cli.PartitionCliSound`. -/

@[expose] public section

namespace Ix.Cli.PartitionVerdict

open Ix.Cli

/-! ## Formatting and aggregate-root verdict -/

/-- Format an `Aggr.CoverageError` matching `Ix.Cli.FormalAggregate`. -/
def formatCoverageError : Aggr.CoverageError → String
  | .unparsedConst addr => s!"failed to decode environment constant {addr} within load depth"
  | .emptyCovered => "empty environment"
  | .manifestShardCountMismatch expected actual =>
    s!"manifest aggregation tree has {actual} leaf/leaves, expected {expected} shard(s)"
  | .manifestShardOutOfRange shard numShards =>
    s!"manifest aggregation tree references shard {shard} (only {numShards} shard(s))"
  | .manifestDuplicateShard shard =>
    s!"manifest aggregation tree references shard {shard} more than once"
  | .manifestMissingShard shard _ =>
    s!"manifest aggregation tree omits shard {shard}"
  | .manifestDuplicateBlock block s1 s2 =>
    s!"manifest lists block {block} in both shard {s1} and shard {s2}"
  | .manifestUncoveredConst addr block =>
    s!"manifest does not cover claimable constant {addr} (block {block})"
  | .manifestEmptyAfterPrune =>
    "manifest aggregation tree is empty after pruning shards with no claimable constants"

/-- Pure aggregate-root check using a precomputed `inert` set: computes
`Aggr.coverageWithInert env inert manifest? structuralAbove` and verifies that `claim`
equals `.checkEnv envCtx rep.root none`, matching
`Ix.Cli.FormalAggregate.expectedClaimForVerify` together with
`expected.all (· == wrapper.claim)`. -/
def checkAggregateRootWithInertPure (env : Ixon.Env) (inert : Std.HashSet Address)
    (envCtx : Ix.ClaimContext) (claim : Ix.Claim)
    (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except String Aggr.CoverageReport := do
  let rep ← (Aggr.coverageWithInert env inert manifest? structuralAbove).mapError
    formatCoverageError
  unless claim == .checkEnv envCtx rep.root none do
    throw "aggregate does not match the requested environment/manifest"
  pure rep

/-- Pure aggregate-root check using `IxVM.ClaimHarness.inertUsers env` (via
`Aggr.coverage`). -/
def checkAggregateRootPure (env : Ixon.Env) (envCtx : Ix.ClaimContext) (claim : Ix.Claim)
    (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except String Aggr.CoverageReport :=
  checkAggregateRootWithInertPure env (IxVM.ClaimHarness.inertUsers env) envCtx claim
    manifest? structuralAbove

/-- Compute `envCtx` via `Ix.ClaimContext.ofEnv env false` and check that `claim`
matches `.checkEnv envCtx rep.root none` for `Aggr.coverageWithInert`. -/
def checkAggregateRootForEnvWithInertPure (env : Ixon.Env) (inert : Std.HashSet Address)
    (claim : Ix.Claim) (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except String (Ix.ClaimContext × Aggr.CoverageReport) := do
  let rep ← (Aggr.coverageWithInert env inert manifest? structuralAbove).mapError
    formatCoverageError
  let envCtx ← Ix.ClaimContext.ofEnv env false
  unless claim == .checkEnv envCtx rep.root none do
    throw "aggregate does not match the requested environment/manifest"
  pure (envCtx, rep)

/-- Compute `envCtx` via `Ix.ClaimContext.ofEnv env false` and check that `claim`
matches `.checkEnv envCtx rep.root none` for `Aggr.coverage`. -/
def checkAggregateRootForEnvPure (env : Ixon.Env) (claim : Ix.Claim)
    (manifest? : Option Ix.Shard.IxesManifestView := none)
    (structuralAbove : Nat := 0) : Except String (Ix.ClaimContext × Aggr.CoverageReport) :=
  checkAggregateRootForEnvWithInertPure env (IxVM.ClaimHarness.inertUsers env) claim
    manifest? structuralAbove

/-! ## Permutation-rank and set helpers -/

/-- Insert `(shardIdx, position)` entries from `xs` into `m`, verifying every entry is
`< n` and appears at most once. -/
def buildRankMapAux (n : Nat) :
    List Nat → Nat → Std.HashMap Nat Nat → Except String (Std.HashMap Nat Nat)
  | [], _, m => .ok m
  | s :: rest, pos, m =>
    if s < n then
      if m.contains s then
        .error s!"partition order repeats shard {s}"
      else
        buildRankMapAux n rest (pos + 1) (m.insert s pos)
    else
      .error s!"partition order references out-of-range shard {s} (numShards = {n})"

/-- Verify that every index `i` with `k ≤ i < n` is present in `ranks`. -/
def checkAllRanksPresent (n : Nat) (ranks : Std.HashMap Nat Nat) (k : Nat) :
    Except String Unit :=
  if k < n then
    if ranks.contains k then checkAllRanksPresent n ranks (k + 1)
    else .error s!"partition order omits shard {k}"
  else .ok ()
termination_by n - k

/-- Verify that `order` is a permutation of `0 .. n - 1` and return its inverse
position map (`shardIdx ↦ position`). -/
def buildRankMap (n : Nat) (order : Array Nat) : Except String (Std.HashMap Nat Nat) := do
  if order.size != n then
    throw s!"partition order has {order.size} entries, expected {n}"
  let ranks ← buildRankMapAux n order.toList 0 {}
  checkAllRanksPresent n ranks 0
  pure ranks

/-- Insert every address in `xs` into `s`. -/
def insertAddrSet : List Address → Std.HashSet Address → Std.HashSet Address
  | [], s => s
  | a :: rest, s => insertAddrSet rest (s.insert a)

/-- Verify that every address in `xs` appears in `ownerOf`. -/
def checkAllInOwnerMap (ownerOf : Std.HashMap Address Nat) :
    List Address → Except String Unit
  | [] => .ok ()
  | a :: rest =>
    if ownerOf.contains a then checkAllInOwnerMap ownerOf rest
    else .error s!"claimable constant {a} is not owned by any shard claim"

/-- Verify that every address in `xs` appears in `allowed`. -/
def checkAllInAddrSet (shardIdx : Nat) (allowed : Std.HashSet Address) :
    List Address → Except String Unit
  | [] => .ok ()
  | a :: rest =>
    if allowed.contains a then checkAllInAddrSet shardIdx allowed rest
    else .error s!"shard {shardIdx} claims ownership of non-claimable constant {a}"

/-! ## Manifest partition and DAG-acyclicity verdict -/

/-- Partition `env`'s claimable constants (under `inert`) across manifest block lists
`shards` using `Aggr.decodeAndCollectOutside`, `Aggr.partitionConsts`,
`Aggr.buildBlockIndex`, and `Aggr.assignCoveredToShards`. Fails closed on empty
`shards`, any constant failing to decode within `Ixon.loadMaxDepth`, an empty claimable
set, any duplicate check-schedule block, or any uncovered claimable constant. -/
def partitionOwnedWithInertPure (env : Ixon.Env) (inert : Std.HashSet Address)
    (shards : Array (Array Address)) : Except String (Array (Array Address)) := do
  if shards.isEmpty then
    throw "partition manifest contains no shards"
  let (decoded, aside) ←
    (Aggr.decodeAndCollectOutside env.consts.toList [] {}).mapError formatCoverageError
  let (rawCovered, _) := Aggr.partitionConsts (Aggr.inertRoleMap env)
    (Ix.ClaimContext.nativeEvalAxiomAddrs env) inert aside decoded [] []
  if rawCovered.isEmpty then
    throw "the manifest selects no nonempty shard (empty claimable environment)"
  let blockToShard ← (Aggr.buildBlockIndex shards).mapError formatCoverageError
  let ownedRaw ← (Aggr.assignCoveredToShards blockToShard rawCovered
    (Array.replicate shards.size [])).mapError formatCoverageError
  pure (ownedRaw.map fun xs => (Aggr.sortDedupList xs).toArray)

/-- Check that every edge target `e ∈ xs` stored in `env.consts` is owned either by
`shardIdx` itself or by a shard with rank strictly smaller than `curRank`. -/
def checkEdgeListDischarged (env : Ixon.Env) (ownerOf : Std.HashMap Address Nat)
    (ranks : Std.HashMap Nat Nat) (shardIdx curRank : Nat) :
    List Address → Except String Unit
  | [] => .ok ()
  | e :: rest =>
    if !env.consts.contains e then
      checkEdgeListDischarged env ownerOf ranks shardIdx curRank rest
    else
      match ownerOf.get? e with
      | none =>
        .error s!"shard {shardIdx} references constant {e} in env, which is owned by no shard"
      | some j =>
        if j == shardIdx then
          checkEdgeListDischarged env ownerOf ranks shardIdx curRank rest
        else
          match ranks.get? j with
          | none => .error s!"internal: owner shard {j} of {e} has no topological rank"
          | some rj =>
            if rj < curRank then
              checkEdgeListDischarged env ownerOf ranks shardIdx curRank rest
            else
              .error s!"shard {shardIdx} (rank {curRank}) depends on {e} owned by shard {j} \
                (rank {rj}), which is not strictly earlier (cycle)"

/-- Check `checkEdgeListDischarged` for all owned constants in `xs`. -/
def checkOwnedListEdgesDischarged (env : Ixon.Env)
    (edges : Std.HashMap Address (Array Address)) (ownerOf : Std.HashMap Address Nat)
    (ranks : Std.HashMap Nat Nat) (shardIdx curRank : Nat) :
    List Address → Except String Unit
  | [] => .ok ()
  | a :: rest => do
    checkEdgeListDischarged env ownerOf ranks shardIdx curRank (edges.getD a #[]).toList
    checkOwnedListEdgesDischarged env edges ownerOf ranks shardIdx curRank rest

/-- Check `checkOwnedListEdgesDischarged` for every shard index `i` with
`k ≤ i < owned.size`. -/
def checkAllOwnedEdgesDischarged (env : Ixon.Env) (owned : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) (ownerOf : Std.HashMap Address Nat)
    (ranks : Std.HashMap Nat Nat) (k : Nat) : Except String Unit :=
  if hk : k < owned.size then
    match ranks.get? k with
    | none => .error s!"internal: shard {k} has no topological rank"
    | some rk => do
      checkOwnedListEdgesDischarged env edges ownerOf ranks k rk owned[k].toList
      checkAllOwnedEdgesDischarged env owned edges ownerOf ranks (k + 1)
  else .ok ()
termination_by owned.size - k

/-- Pure, total manifest partition and DAG-acyclicity verdict mirroring
`Ix.Shard.coveredOwnersWithGraph` and `Ix.Shard.findShardTopoOrder` (using a
precomputed `inert` set). Returns a verified topological order `order` (dependencies
before dependents). -/
def checkShardDagWithInertPure (env : Ixon.Env) (inert : Std.HashSet Address)
    (shards : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) : Except String (Array Nat) := do
  let owned ← partitionOwnedWithInertPure env inert shards
  let ownerOf ← (Aggr.buildBlockIndex owned).mapError formatCoverageError
  let deps := Ix.Shard.shardDepsOf shards.size owned edges
  let some order := Ix.Shard.findShardTopoOrder deps
    | throw "shard partition dependency graph has a cycle (not DAG-closed)"
  let ranks ← buildRankMap shards.size order
  checkAllOwnedEdgesDischarged env owned edges ownerOf ranks 0
  pure order

/-- Pure, total manifest partition and DAG-acyclicity verdict using
`IxVM.ClaimHarness.inertUsers env`. -/
def checkShardDagPure (env : Ixon.Env) (shards : Array (Array Address))
    (edges : Std.HashMap Address (Array Address)) : Except String (Array Nat) :=
  checkShardDagWithInertPure env (IxVM.ClaimHarness.inertUsers env) shards edges

/-! ## Bridging prepared shard claims to `Aggr.coverage` -/

/-- Boolean membership test for `Ix.Claim` using its structural `BEq` instance,
matching `Array.contains` in `Ix.Cli.FormalAiur.verifyWith`. -/
def claimInList (c : Ix.Claim) : List Ix.Claim → Bool
  | [] => false
  | x :: xs => (x == c) || claimInList c xs

/-- Reject any list of `Ix.Claim` containing duplicate entries. -/
def checkNoDupClaims : List Ix.Claim → Except String Unit
  | [] => .ok ()
  | c :: rest =>
    if claimInList c rest then
      .error "expected shard claim list contains a duplicate claim"
    else
      checkNoDupClaims rest

/-- One prepared shard `CheckEnv` claim paired with its explicit owned and assumed
constant leaf lists (for example extracted from `Aggr.Reference.PreparedShard` via
`Aggr.treeLeaves`). -/
structure ShardClaimEntry where
  /-- The shard's `CheckEnv` claim. -/
  claim : Ix.Claim
  /-- The shared claim context committed to by `claim`. -/
  ctx : Ix.ClaimContext
  /-- Constants owned (checked) by this shard. -/
  owned : Array Address
  /-- Constants assumed (frontier leaves) by this shard. -/
  asm : Array Address
  deriving Repr, Inhabited

/-- Verify that each shard entry in `xs` shares `envCtx`, has non-empty `owned` whose
canonical Merkle root matches `entry.claim`, has `asm` whose canonical Merkle root
matches `entry.claim`'s optional assumptions, and owns only constants in `coveredSet`. -/
def checkShardEntriesList (envCtx : Ix.ClaimContext) (coveredSet : Std.HashSet Address) :
    List ShardClaimEntry → Nat → Except String Unit
  | [], _ => .ok ()
  | entry :: rest, idx => do
    unless entry.ctx == envCtx do
      throw s!"shard {idx} claim context does not match the environment claim context"
    let some ownedRoot := Aggr.canonicalRoot entry.owned
      | throw s!"shard {idx} has an empty owned constant set"
    let asmRoot? := Aggr.canonicalRoot entry.asm
    unless entry.claim == .checkEnv envCtx ownedRoot asmRoot? do
      throw s!"shard {idx} claim does not match canonical owned/assumption roots"
    checkAllInAddrSet idx coveredSet entry.owned.toList
    checkShardEntriesList envCtx coveredSet rest (idx + 1)

/-- Collect the deduplicated owning shard indices of `xs` under `ownerOf`.
Self-edges are preserved so `Ix.Shard.findShardTopoOrder` rejects self-assuming shards
as cycles. -/
def collectOwnerIndices (ownerOf : Std.HashMap Address Nat) :
    List Address → Std.HashSet Nat → Array Nat → Array Nat
  | [], _, acc => acc
  | x :: rest, seen, acc =>
    match ownerOf.get? x with
    | some j =>
      if seen.contains j then collectOwnerIndices ownerOf rest seen acc
      else collectOwnerIndices ownerOf rest (seen.insert j) (acc.push j)
    | none => collectOwnerIndices ownerOf rest seen acc

/-- Build the inter-shard assumption dependency adjacency list for `entries` from each
shard's explicit `asm` array and `ownerOf`. -/
def asmDepsOf (ownerOf : Std.HashMap Address Nat) (entries : Array ShardClaimEntry) :
    Array (Array Nat) :=
  entries.map fun e => collectOwnerIndices ownerOf e.asm.toList {} #[]

/-- Check that every assumed constant `x ∈ xs` is owned by some shard whose rank in
`ranks` is strictly smaller than `curRank`. Rejects uncovered assumptions,
self-assumptions, and cycles. -/
def checkAssumptionsDischargedList (ownerOf : Std.HashMap Address Nat)
    (ranks : Std.HashMap Nat Nat) (shardIdx curRank : Nat) :
    List Address → Except String Unit
  | [] => .ok ()
  | x :: rest =>
    match ownerOf.get? x with
    | none =>
      .error s!"shard {shardIdx} assumes constant {x}, which is owned by no shard"
    | some j =>
      match ranks.get? j with
      | none => .error s!"internal: owner shard {j} of {x} has no topological rank"
      | some rj =>
        if rj < curRank then
          checkAssumptionsDischargedList ownerOf ranks shardIdx curRank rest
        else
          .error s!"shard {shardIdx} (rank {curRank}) assumes {x} owned by shard {j} \
            (rank {rj}), which is not strictly earlier (cycle or self-assumption)"

/-- Check `checkAssumptionsDischargedList` for every entry index `i` with
`k ≤ i < entries.size`. -/
def checkAllEntryAsmDischarged (entries : Array ShardClaimEntry)
    (ownerOf : Std.HashMap Address Nat) (ranks : Std.HashMap Nat Nat) (k : Nat) :
    Except String Unit :=
  if hk : k < entries.size then
    match ranks.get? k with
    | none => .error s!"internal: shard {k} has no topological rank"
    | some rk => do
      checkAssumptionsDischargedList ownerOf ranks k rk entries[k].asm.toList
      checkAllEntryAsmDischarged entries ownerOf ranks (k + 1)
  else .ok ()
termination_by entries.size - k

/-- Verify that prepared shard claims `entries` partition `Aggr.coverageWithInert env
inert none 0` cleanly under shared context `envCtx`:
1. `Aggr.coverageWithInert env inert none 0` succeeds with report `rep` (zero unparsed
   constants, non-empty claimable set).
2. `entries` is non-empty, each entry shares `envCtx`, has non-empty `owned` and
   optional `asm` whose canonical Merkle roots equal `entry.claim`, and owns only
   constants in `rep.covered`.
3. `entries.map (·.claim)` has no duplicates.
4. `entries.map (·.owned)` has no duplicate owners within or across shards, and covers
   every constant in `rep.covered`.
5. `Ix.Shard.findShardTopoOrder` over `asmDepsOf ownerOf entries` succeeds with a
   permutation `order` of `0 .. entries.size - 1` such that every assumed leaf of every
   shard is owned by a strictly earlier shard in `order`. -/
def checkPartitionClaimCoverageWithInertPure (env : Ixon.Env)
    (inert : Std.HashSet Address) (envCtx : Ix.ClaimContext)
    (entries : Array ShardClaimEntry) : Except String (Aggr.CoverageReport × Array Nat) := do
  let rep ← (Aggr.coverageWithInert env inert none 0).mapError formatCoverageError
  if entries.isEmpty then
    throw "the manifest selects no nonempty shard, so no proof can be bound to one"
  let coveredSet := insertAddrSet rep.covered.toList {}
  checkShardEntriesList envCtx coveredSet entries.toList 0
  checkNoDupClaims (entries.map (·.claim)).toList
  let ownerOf ← (Aggr.buildBlockIndex (entries.map (·.owned))).mapError formatCoverageError
  checkAllInOwnerMap ownerOf rep.covered.toList
  let deps := asmDepsOf ownerOf entries
  let some order := Ix.Shard.findShardTopoOrder deps
    | throw "shard partition dependency graph has a cycle (not DAG-closed)"
  let ranks ← buildRankMap entries.size order
  checkAllEntryAsmDischarged entries ownerOf ranks 0
  pure (rep, order)

/-- Specialization of `checkPartitionClaimCoverageWithInertPure` using
`IxVM.ClaimHarness.inertUsers env`. -/
def checkPartitionClaimCoveragePure (env : Ixon.Env) (envCtx : Ix.ClaimContext)
    (entries : Array ShardClaimEntry) : Except String (Aggr.CoverageReport × Array Nat) :=
  checkPartitionClaimCoverageWithInertPure env (IxVM.ClaimHarness.inertUsers env) envCtx
    entries

/-! ## Post-decode shard proof-set verdict -/

/-- One decoded proof submission and its cryptographic verification outcome in the
post-decode loop of `Ix.Cli.FormalAiur.verifyWith`. -/
structure SubmittedShardProof where
  /-- The claim bundled in `wrapper.claim`. -/
  claim : Ix.Claim
  /-- Whether `wrapper.proof` is a shrunk `IXSTARK6` envelope (`StarkShrinker.isShrunk`). -/
  isShrunk : Bool := false
  /-- Whether `wrapper.proof` is a legacy compressed envelope (`Compression.isCompressed`). -/
  isCompressed : Bool := false
  /-- Whether cryptographic verification succeeded (`verifyOne` succeeded, or
  `verifyShrunk` returned exit code `0`). -/
  verified : Bool := false
  /-- Pure claim-policy context for `ClaimPolicy.admitPure`. The verdict enforces
  `admitCtx.claim == claim` and `admitCtx.assumptionsDischarged == deferOutput`. -/
  admitCtx : ClaimPolicy.AdmitCtx
  deriving Inhabited

/-- Result of an accepted partition proof-set check (`checkPartitionProofSetPure`). -/
structure VerifiedPartitionSet where
  /-- Covered claims in submission order (duplicate-free permutation of `expected`). -/
  covered : Array Ix.Claim
  /-- `ClaimPolicy.Admitted` records aligned index-for-index with `submitted`. -/
  admitted : Array ClaimPolicy.Admitted
  /-- Whether full-partition assumption discharge applied (`!expected.isEmpty && isFullPartition`). -/
  deferOutput : Bool
  deriving Inhabited

/-- Check optional explicit `--binding-proof` pairing against a submitted proof,
matching `Ix.Cli.FormalAiur.verifyWith`. -/
def checkBindingPairing (bindingTable? : Option Address) (claim : Ix.Claim)
    (isShrunk isCompressed : Bool) (admitBindingProof? : Option Address) :
    Except String Unit :=
  match bindingTable? with
  | none => .ok ()
  | some table =>
    if isShrunk || isCompressed then
      .error "--binding-proof pairs with IxVM proofs of check and check-env claims, \
        not with a compressed or shrunk aggregation root"
    else
      match claim with
      | .check ctx .. | .checkEnv ctx .. =>
        if ctx.literalClass then
          .error s!"the claim is relative to literal class {ctx.binding}, not a role table, \
            so --binding-proof for role table {table} cannot discharge it"
        else if ctx.binding != table then
          .error s!"the claim is relative to role table {ctx.binding}, but the binding proof \
            is for role table {table}"
        else if admitBindingProof? != some table then
          .error s!"admission context binding proof does not match verified binding table {table}"
        else .ok ()
      | _ => .error "--binding-proof pairs only with check and check-env claims"

/-- Recursive core of `checkPartitionProofSetPure`. Accumulates `covered` and `admitted`
in reverse order and reverses on completion. -/
def checkPartitionProofSetAux (expectedList : List Ix.Claim) (deferOutput multiShard : Bool)
    (bindingTable? : Option Address) :
    List SubmittedShardProof → List Ix.Claim → List ClaimPolicy.Admitted →
    Except String (List Ix.Claim × List ClaimPolicy.Admitted)
  | [], covRev, admRev => .ok (covRev.reverse, admRev.reverse)
  | s :: rest, covRev, admRev => do
    unless claimInList s.claim expectedList do
      throw "proof does not match a requested manifest shard"
    if claimInList s.claim covRev then
      throw "duplicate shard proof"
    if s.isCompressed then
      throw "legacy compressed proof is refused on the formal partition path"
    if s.isShrunk && deferOutput && multiShard then
      throw "shrunk IXSTARK6 proofs cannot be verified together in a multi-shard \
        --ixe --ixes partition check; verify shrunk proofs individually (with --shard) \
        or via --aggregate"
    checkBindingPairing bindingTable? s.claim s.isShrunk s.isCompressed s.admitCtx.bindingProof
    unless s.admitCtx.claim == s.claim do
      throw "admission context claim does not match submitted proof claim"
    if s.admitCtx.assumptionsDischarged != deferOutput then
      throw "admission context assumptionsDischarged does not match partition mode"
    let adm ← ClaimPolicy.admitPure s.admitCtx
    unless s.verified do
      throw "submitted shard proof failed cryptographic verification"
    checkPartitionProofSetAux expectedList deferOutput multiShard bindingTable?
      rest (s.claim :: covRev) (adm :: admRev)

/-- Pure, total post-decode shard proof-set verdict mirroring
`Ix.Cli.FormalAiur.verifyWith`. Enforces non-empty duplicate-free `expected`,
`deferOutput := !expected.isEmpty && isFullPartition`, membership of every submitted
claim in `expected`, no duplicate submissions, rejection of compressed proofs,
rejection of shrunk `IXSTARK6` proofs when `deferOutput && expected.size > 1`,
optional explicit `--binding-proof` pairing, `ClaimPolicy.admitPure` with matching
claim and `assumptionsDischarged := deferOutput`, cryptographic verification
(`verified = true`), and full coverage of `expected`. -/
def checkPartitionProofSetPure (expected : Array Ix.Claim)
    (submitted : Array SubmittedShardProof) (isFullPartition : Bool := true)
    (bindingTable? : Option Address := none) : Except String VerifiedPartitionSet := do
  if expected.isEmpty then
    throw "the manifest selects no nonempty shard, so no proof can be bound to one"
  let expectedList := expected.toList
  checkNoDupClaims expectedList
  let deferOutput := !expected.isEmpty && isFullPartition
  let (coveredList, admittedList) ← checkPartitionProofSetAux expectedList deferOutput
    (expected.size > 1) bindingTable? submitted.toList [] []
  let covered := coveredList.toArray
  unless expected.all (fun c => claimInList c coveredList) do
    throw "proofs do not cover every requested nonempty shard"
  pure { covered, admitted := admittedList.toArray, deferOutput }

/-! ## Combined full-partition verdict -/

/-- Result of an accepted full-partition check (`checkPartitionCoveragePure`). -/
structure PartitionVerdictResult where
  /-- Coverage report from `Aggr.coverageWithInert env inert none 0`. -/
  report : Aggr.CoverageReport
  /-- Verified topological ordering of shard indices (`0 .. entries.size - 1`),
  dependencies before dependents. -/
  order : Array Nat
  /-- Accepted, duplicate-free proof set in bijection with `entries`. -/
  proofSet : VerifiedPartitionSet

/-- Combined pure verdict for a full off-circuit `ix verify --ixe --ixes` run
(`shard = none`, `deferOutput = true`), using a precomputed `inert` set. Checks both
partition claim coverage / DAG acyclicity (`checkPartitionClaimCoverageWithInertPure`)
and the submitted shard proof set (`checkPartitionProofSetPure`). -/
def checkPartitionCoverageWithInertPure (env : Ixon.Env) (inert : Std.HashSet Address)
    (envCtx : Ix.ClaimContext) (entries : Array ShardClaimEntry)
    (submitted : Array SubmittedShardProof) (bindingTable? : Option Address := none) :
    Except String PartitionVerdictResult := do
  let (report, order) ← checkPartitionClaimCoverageWithInertPure env inert envCtx entries
  let proofSet ← checkPartitionProofSetPure (entries.map (·.claim)) submitted
    (isFullPartition := true) (bindingTable? := bindingTable?)
  pure { report, order, proofSet }

/-- Combined pure verdict for a full off-circuit `ix verify --ixe --ixes` run using
`IxVM.ClaimHarness.inertUsers env`. -/
def checkPartitionCoveragePure (env : Ixon.Env) (envCtx : Ix.ClaimContext)
    (entries : Array ShardClaimEntry) (submitted : Array SubmittedShardProof)
    (bindingTable? : Option Address := none) : Except String PartitionVerdictResult :=
  checkPartitionCoverageWithInertPure env (IxVM.ClaimHarness.inertUsers env) envCtx entries
    submitted bindingTable?

end Ix.Cli.PartitionVerdict

end
