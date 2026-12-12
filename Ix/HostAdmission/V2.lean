module

public import Ix.HostAdmission

/-! Optional IXHC v2 envelope. The replay caller supplies the trusted checker
identity, limits and pin mode independently. Untrusted bytes never select a
weaker replay policy. Version 1 inputs retain their existing entry point. -/

@[expose] public section

namespace Ix.HostAdmission.V2

open Ix.Kernel.Admission Ixon

/-- Checker identity is the admission hash of the executable bytes. -/
def buildId : IO Address := do
  return Address.admissionHash (← IO.FS.readBinFile (← IO.appPath))

/-- 0 means absent, 1 denotes a logical record, and 2 a typing-tier record.
A record can be inert. A logical main marker alone implies no typing theorem. -/
def mainTag (artifact : Ixon.Env) (limits : Limits) {statement : Statement}
    (checked : Checked statement artifact limits) : Except Error UInt8 := do
  let some a := artifact.main | return 0
  let cs ← (decodeRecords limits checked.run.prepared.records).mapError (.preparation ∘ .bytes)
  let (logical, tier) := partitionTier cs
  if tier.any (fun (_, b, _) => a == b) then return 2
  if logical.any (fun (b, _) => a == b) then return 1
  throw (.identity "main missing from admission partitions")

/-- Encode the trusted local policy, including every configured bound.
Overflow is rejected before the fixed-width conversion. -/
def header (checker : Address) (limits : Limits) (pins : RolePins) :
    Except Error ByteArray := do
  let mode ← match pins with
    | .committed => pure (0 : UInt8)
    | .trustAnchors => pure 1
    | .asBound => throw (.identity "IXHC v2 requires pinned trust anchors")
  let table ← Ix.Kernel.Reader.defaultTableAddress.mapError .encoding
  unless checker.hash.size == 32 && table.hash.size == 32 do
    throw (.identity "invalid checker or reference-table digest width")
  let values := #[limits.maxRecords, limits.maxBlobs, limits.maxTotalBytes,
    limits.maxRecordBytes, limits.maxRecordUnivNodes, limits.maxDepth, limits.levelBudget]
  unless (values ++ limits.workers.toArray).all (· < 2^64) do
    throw (.identity "IXHC v2 limits must fit in 64 bits")
  return runPut do
    putBytes Statement.magic
    putU8 2
    putU8 mode
    Serialize.put checker
    Serialize.put table
    for n in values do putU64LE n.toUInt64
    match limits.workers with
    | none => putU8 0
    | some n => putU8 1 *> putU64LE n.toUInt64

/-- An interned expression. Children precede parents and are represented by
indices, so equality of node keys never unfolds a shared expression. -/
inductive Node where
  | leaf (e : Ixon.Expr)
  | app (f a : Nat)
  | lam (t b : Nat)
  | all (t b : Nat)
  | letE (nonDep : Bool) (mode : Ixon.LetMode) (t v b : Nat)
  | prj (i j : UInt64) (v : Nat)
  deriving BEq, Hashable

structure Dag where
  ids : Std.HashMap Node Nat := {}
  nodes : Array Node := #[]

def intern (key : Node) : StateT Dag Option Nat := do
  if let some n := (← get).ids[key]? then return n
  let n := (← get).nodes.size
  modify fun d => { ids := d.ids.insert key n, nodes := d.nodes.push key }
  return n

/-- Resolve references only to already processed table entries. -/
def indexExpr (table : Array Nat) : Ixon.Expr → StateT Dag Option Nat
  | .app f a => do intern (.app (← indexExpr table f) (← indexExpr table a))
  | .lam t b => do intern (.lam (← indexExpr table t) (← indexExpr table b))
  | .all t b => do intern (.all (← indexExpr table t) (← indexExpr table b))
  | .letE n m t v b => do
    intern (.letE n m (← indexExpr table t) (← indexExpr table v) (← indexExpr table b))
  | .prj i j v => do intern (.prj i j (← indexExpr table v))
  | .share n => do liftM table[n.toNat]?
  | e => intern (.leaf e)

def buildDag (c : Ixon.Constant) : StateT Dag Option (Array Nat × Array Nat) := do
  let mut table := #[]
  let mut seen : Std.HashSet Nat := {}
  for e in c.sharing do
    let n ← indexExpr table e
    guard (!seen.contains n)
    seen := seen.insert n
    table := table.push n
  return (table, ← c.info.binderRoots.mapM (indexExpr table))

def bump (counts : Array Nat) (amount id : Nat) : Array Nat :=
  counts.modify id fun n => min 2 (n + amount)

/-- Every sharing entry must denote a distinct repeated subterm of the
expanded roots. The compiler can inline every occurrence despite allocating
a slot. Count occurrences on the DAG, saturating at two, without expansion.
This condition does not prescribe a unique sharing layout. -/
def validSharing (c : Ixon.Constant) : Bool := Id.run do
  if c.sharing.isEmpty then return true
  let some ((table, roots), dag) := buildDag c {} | return false
  let mut counts := roots.foldl (fun acc n => bump acc 1 n) (Array.replicate dag.nodes.size 0)
  for k in [:dag.nodes.size] do
    let i := dag.nodes.size - k - 1
    let amount := counts[i]?.getD 0
    if let some node := dag.nodes[i]? then
      match node with
      | .leaf _ => pure ()
      | .prj _ _ v => counts := bump counts amount v
      | .app x y | .lam x y | .all x y =>
        counts := bump (bump counts amount x) amount y
      | .letE _ _ t v b =>
        counts := bump (bump (bump counts amount t) amount v) amount b
  return table.all (fun n => counts[n]? == some 2)

/-- Additional v2 record policy. This checks annotation shape and sharing
reachability. It gives no semantic interpretation to annotations and does
not require the compiler's particular choice of sharing. Admission already
authenticated and bounded each record. Ignore any materialized cache. -/
def checkRecords (artifact : Ixon.Env) (limits : Limits) : Except Error Unit := do
  for (a, record) in artifact.consts do
    let c ← (Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes
      record.rawBytes).mapError .encoding
    unless c.bindersCanonical && c.bindersComplete && c.modesCanonical do
      throw (.identity s!"v2 requires complete canonical binder and mode data at {a}")
    unless validSharing c do
      throw (.identity s!"v2 requires distinct repeated sharing candidates at {a}")

/-- Canonical framing for a completed v1 check. The CLI has already
computed the main's partition while deriving the tier notices. Replay
independently recovers the partition from the new checked run. -/
def frame (checker : Address) (artifact : Ixon.Env) (limits : Limits) (pins : RolePins) (statement : Statement)
    (tierMain : Option Address) : Except Error ByteArray := do
  let prefixBytes ← header checker limits pins
  checkRecords artifact limits
  let partition ← match statement.main, tierMain with
    | none, none => pure (0 : UInt8)
    | some _, none => pure 1
    | some a, some b =>
      unless a == b do throw (.identity "inconsistent tier main")
      pure 2
    | none, some _ => throw (.identity "unexpected tier main")
  let canonical ← statement.bytes.mapError .encoding
  return prefixBytes.push partition ++ canonical

/-- Version 1 is a canonical, self-delimiting terminal field.
Reconstruction on replay enforces its exact bytes and all v2 metadata. -/
def issue (checker : Address) (artifact : Ixon.Env) (limits : Limits)
    (pins : RolePins := .committed) :
    Except Error (ByteArray × (Σ statement, Checked statement artifact limits)) := do
  let ⟨statement, checked⟩ ← certify artifact limits pins
  let partition ← mainTag artifact limits checked
  let bytes ← frame checker artifact limits pins statement (if partition == 2 then artifact.main else none)
  return (bytes, ⟨statement, checked⟩)

/-- Authenticate before replay. Passing a v1 statement to this entry always
fails. The metadata can neither select settings nor assert prior success. -/
def verifyAddressed (checker expected : Address) (raw : ByteArray) (artifact : Ixon.Env)
    (limits : Limits) (pins : RolePins := .committed) :
    Except Error (Σ statement, Checked statement artifact limits) := do
  unless Address.admissionHash raw == expected do
    throw (.identity "v2 statement address mismatch")
  let localHeader ← header checker limits pins
  unless raw.extract 0 localHeader.size == localHeader do
    throw (.identity "v2 version, checker build, reference table, limits or pin policy differs")
  let (actual, checked) ← issue checker artifact limits pins
  unless raw == actual do throw (.identity "v2 commitments differ from replay")
  return checked

end Ix.HostAdmission.V2
