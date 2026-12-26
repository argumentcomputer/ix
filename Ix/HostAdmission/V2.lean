module

public import Ix.HostAdmission
public import Ix.CompileM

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
  unless checker.hash.size == 64 && table.hash.size == 64 do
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

/-- Pure structural expansion of an `Ixon.Expr` against resolved backward
sharing entries, enforcing `maxDepth`. -/
def expandExprBounded (maxDepth : Nat) (resolved : Array Ixon.Expr)
    (entry : Option Nat) (root : Nat) : Nat → Ixon.Expr → Except Ix.CompileM.SharingError Ixon.Expr
  | 0, _ => .error (.resourceExhausted "depth" maxDepth)
  | fuel + 1, e =>
    match e with
    | .share idx =>
      match resolved[idx.toNat]? with
      | some expanded => .ok expanded
      | none =>
        match entry with
        | some i =>
          if idx.toNat < resolved.size then .error (.nonBackwardShare i idx)
          else .error (.shareOutOfRange (some i) idx resolved.size)
        | none => .error (.shareOutOfRange none idx resolved.size)
    | .prj t f v => .prj t f <$> expandExprBounded maxDepth resolved entry root fuel v
    | .app f a =>
      .app <$> expandExprBounded maxDepth resolved entry root fuel f
           <*> expandExprBounded maxDepth resolved entry root fuel a
    | .lam t b =>
      .lam <$> expandExprBounded maxDepth resolved entry root fuel t
           <*> expandExprBounded maxDepth resolved entry root fuel b
    | .all t b =>
      .all <$> expandExprBounded maxDepth resolved entry root fuel t
           <*> expandExprBounded maxDepth resolved entry root fuel b
    | .letE nd m t v b =>
      .letE nd m <$> expandExprBounded maxDepth resolved entry root fuel t
                 <*> expandExprBounded maxDepth resolved entry root fuel v
                 <*> expandExprBounded maxDepth resolved entry root fuel b
    | leaf => .ok leaf

/-- Canonical DAG-shared normalization matching `Ix.CompileM.buildConstantWithSharing`:
expands every backward sharing reference into the expression roots, applies
`Ix.CompileM.dagShareRoots`, drops `binders`, and checks `maxDepth` and
`maxOutputBytes`. -/
def normalizedBody (c : Ixon.Constant) (limits : Ix.CompileM.Limits) :
    Except Error Ixon.Constant := do
  let mut resolved : Array Ixon.Expr := Array.mkEmpty c.sharing.size
  for h : i in [:c.sharing.size] do
    let e ← (expandExprBounded limits.maxDepth resolved (some i) i (limits.maxDepth + 1)
      c.sharing[i]).mapError fun e => .identity s!"v2 sharing normalization failed ({e})"
    resolved := resolved.push e
  let roots := Ix.CompileM.constantInfoRoots c.info
  let mut expanded : Array Ixon.Expr := Array.mkEmpty roots.size
  for h : r in [:roots.size] do
    let e ← (expandExprBounded limits.maxDepth resolved none r (limits.maxDepth + 1)
      roots[r]).mapError fun e => .identity s!"v2 sharing normalization failed ({e})"
    expanded := expanded.push e
  let some (sharing, shRoots) := Ix.CompileM.dagShareRoots expanded
    | throw (.identity "v2 sharing normalization failed (share in expanded input)")
  let info ← (Ix.CompileM.withRoots c.info shRoots).mapError fun e =>
    .identity s!"v2 sharing normalization failed ({e})"
  let out : Ixon.Constant := { info, sharing, refs := c.refs, univs := c.univs, binders := #[] }
  let raw := Ixon.serConstant out
  if raw.size > limits.maxOutputBytes then
    throw (.identity s!"v2 sharing normalization failed (output {raw.size} > {limits.maxOutputBytes})")
  pure out

/-- Role evidence is written by the separate closed-proof writer. Index
the committed records by their normalized bodies so *only* the committed
encoding can serve as evidence for each such body. An ordinary theorem
with the same expression roots still uses the compiler layout. Never take this table from input. -/
def evidenceEncodings : Except Error (Std.HashMap ByteArray ByteArray) := do
  let mut encodings : Std.HashMap ByteArray ByteArray := {}
  for (_, c) in ← Ix.Kernel.Reader.evidenceRecords.mapError Error.encoding do
    let key := Ixon.serConstant (← normalizedBody c {})
    let raw := Ixon.serConstant c
    if let some old := encodings[key]? then
      unless old == raw do throw (.identity "conflicting committed evidence encodings")
    encodings := encodings.insert key raw
  return encodings

/-- Match the complete wire encoding, including table order and the exact
positions of references. Ordinary records retain their binder data. -/
def checkSharing (limits : Limits) (isProof : Bool) (c : Ixon.Constant) (raw : ByteArray) :
    Except Error Bool := do
  let normalized ← normalizedBody c {
    maxDepth := limits.maxDepth, maxOutputBytes := limits.maxRecordBytes }
  if isProof then
    if let some committed := (← evidenceEncodings)[Ixon.serConstant normalized]? then
      return raw == committed
  return raw == Ixon.serConstant { normalized with binders := c.binders }

/-- V2 checks the authenticated bytes again independently of the materialized
cache. It checks annotation shape without assigning meaning to annotations. -/
def checkRecords (artifact : Ixon.Env) (limits : Limits) : Except Error Unit := do
  -- The authenticated binding section determines a record's use. The
  -- expected bytes always come from local policy, never from this table.
  let some table := artifact.roleBinding.bind (Ix.Kernel.RoleTable.ofBytes ·.bytes)
    | throw (.identity "v2 requires a canonical role binding")
  let mut proofs : Std.HashSet Address := {}
  for (_, entries) in table.evidence do
    for entry in entries do
      if let .proof addr := entry then proofs := proofs.insert addr
  for (a, record) in artifact.consts do
    let c ← (Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes
      record.rawBytes).mapError .encoding
    unless c.bindersCanonical && c.bindersComplete && c.modesCanonical do
      throw (.identity s!"v2 requires complete canonical binder and mode data at {a}")
    unless ← checkSharing limits (proofs.contains a) c record.rawBytes do
      throw (.identity s!"v2 requires canonical sharing at {a}")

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
