import Ix.Address
import IxDE.Store.Core
import IxDE.Store.WorkspaceRevision
import IxDE.Wiki.Core
import IxDE.Issues.Core
import IxDE.Issues.Reviews
import IxDE.AgentM.Episode
import IxDE.IxNS.Types
import IxDE.Git.Plumbing

/-!
# `IxDE.Git.OrphanRefs` — Headless/Orphan Refs with Atomic CAS over Canonical `IxDE` Wire Codecs

Manages IxDE 0.7 orphan/headless Git refs written atomically via `update-ref --stdin` with
compare-and-swap (`oldoid`) conflict detection (`GitError.refConflict`):
- `refs/ixde/wiki` — directly reuses `IxDE.Wiki.WikiPageOp` (`E9 18`)
- `refs/ixde/issues` — directly reuses `IxDE.Issues.IssueOp` (`E9 19`) and
  `IxDE.Issues.Reviews.ReviewRecord` (`E9 1A`, also supported on `refs/ixde/reviews`)
- `refs/ixde/agents/<id>` — directly reuses `IxDE.AgentM.EventsLogEnvelope` (`E9 0B`)
- `refs/ixde/ns` — directly reuses `IxDE.IxNS.EpochCheckpointV1` (`EA 07`)
- `refs/ixde/op-log` — directly reuses `IxDE.Store.OpEntry` (`E9 0B`) and
  `IxDE.Store.WorkspaceRevision` (`E9 0A`, also supported on `refs/ixde/revs`)

**ZERO duplicated wire codecs!** Every record is encoded/decoded through Lean's canonical
`IxDE.{Store,Wiki,Issues,AgentM,IxNS}` modules and stored as a real binary Git blob inside a
canonically sorted tree under a real Git commit so `git fsck --full --strict` passes exit 0.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git

open IxDE.AgentM.Wire
open IxDE.Store
open IxDE.Wiki
open IxDE.Issues
open IxDE.Issues.Reviews
open IxDE.AgentM
open IxDE.IxNS

/-! ## 1. Canonical Orphan/Headless Ref Names & Agent-ID Validation -/

def REF_IXDE_WIKI          : String := "refs/ixde/wiki"
def REF_IXDE_ISSUES        : String := "refs/ixde/issues"
def REF_IXDE_REVIEWS       : String := "refs/ixde/reviews"
def REF_IXDE_AGENTS_PREFIX : String := "refs/ixde/agents/"
def REF_IXDE_NS            : String := "refs/ixde/ns"
def REF_IXDE_OP_LOG        : String := "refs/ixde/op-log"
def REF_IXDE_REVS          : String := "refs/ixde/revs"

private def isAgentIdChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-' || c == '_' || c == '.'

/-- Validate an agent identifier and construct its canonical orphan ref `refs/ixde/agents/<id>`. -/
def agentRef (agentId : String) : Except GitError String := do
  match agentId.toList with
  | [] => throw (.invalidIdentifier "agent id" agentId "cannot be empty")
  | c0 :: rest =>
    let startOk := ('a' ≤ c0 && c0 ≤ 'z') || ('0' ≤ c0 && c0 ≤ '9')
    if !startOk || !rest.all isAgentIdChar then
      throw (.invalidIdentifier "agent id" agentId "must match [a-z0-9][a-z0-9._-]*")
    let refName := REF_IXDE_AGENTS_PREFIX ++ agentId
    validateRefName refName
    return refName

/-! ## 2. Generic Atomic CAS Orphan Ref Storage -/

/-- Decoded record retrieved from an orphan/headless Git ref. -/
structure OrphanRecord (α : Type) where
  refName    : String
  commitOid  : GitOid
  blobOid    : GitOid
  recordAddr : Address
  value      : α
  deriving Repr

/-- Metadata returned on successful atomic CAS commit to an orphan/headless Git ref. -/
structure OrphanWriteResult where
  refName    : String
  commitOid  : GitOid
  blobOid    : GitOid
  recordAddr : Address
  deriving BEq, Repr

/-- Atomically commit raw canonical binary `bytes` at `blobPath` under an orphan/headless ref
    `refName`, linking `expectedOld` as Git commit parent when present and verifying CAS via
    `update-ref --stdin` (returning `GitError.refConflict` on stale `expectedOld`). -/
def writeOrphanBytesCas (repo : GitRepo) (refName : String) (expectedOld : Option GitOid)
    (blobPath : String) (bytes : ByteArray) (commitMsg : String)
    (timestampSeconds : Nat := 0) : IO (Except GitError OrphanWriteResult) := do
  match validateRefName refName with
  | .error e => return .error e
  | .ok () => pure ()
  let parts := (blobPath.splitOn "/").filter (!·.isEmpty)
  if parts.isEmpty then
    return .error (.invalidIdentifier "orphan blob path" blobPath "path cannot be empty")
  let baseTree? ← match expectedOld with
    | none => pure none
    | some oldCommit =>
      match ← readCommit repo oldCommit with
      | .ok info => pure (some info.tree)
      | .error e => return .error e
  let (rootTree, blobOid) ← match ← putTreePathBlob repo baseTree? parts bytes with
    | .ok r => pure r
    | .error e => return .error e
  let commitOid ← match ← commitTree repo rootTree expectedOld.toList commitMsg timestampSeconds with
    | .ok cid => pure cid
    | .error e => return .error e
  match ← casRef repo refName expectedOld commitOid with
  | .error e => return .error e
  | .ok () =>
    return .ok {
      refName
      commitOid
      blobOid
      recordAddr := Address.b2m16Pure bytes
    }

/-- Default maximum orphan-ref blob byte cap checked before reading (`16 MiB`, `P2-13`). -/
def DEFAULT_MAX_ORPHAN_BYTES : Nat := 16 * 1024 * 1024

/-- Read raw binary bytes stored at `blobPath` on orphan/headless ref `refName`,
    enforcing pre-read `maxBytes` ceiling via `blobSize` and bounded `readBlob` (`P2-13`). -/
def readOrphanBytes (repo : GitRepo) (refName : String) (blobPath : String)
    (maxBytes : Nat := DEFAULT_MAX_ORPHAN_BYTES) :
    IO (Except GitError (Option (GitOid × GitOid × ByteArray))) := do
  match validateRefName refName with
  | .error e => return .error e
  | .ok () => pure ()
  let parts := (blobPath.splitOn "/").filter (!·.isEmpty)
  if parts.isEmpty then
    return .error (.invalidIdentifier "orphan blob path" blobPath "path cannot be empty")
  let tip? ← match ← readRef repo refName with
    | .ok r => pure r
    | .error e => return .error e
  let some tip := tip?
    | return .ok none
  let info ← match ← readCommit repo tip with
    | .ok i => pure i
    | .error e => return .error e
  match ← readTreePathBlob repo info.tree parts (some maxBytes) with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some (blobOid, bytes)) => return .ok (some (tip, blobOid, bytes))

private def mapWireErr (e : String) : GitError :=
  .wireFormat e

private def readOrphanDecoded {α : Type} (repo : GitRepo) (refName blobPath : String)
    (decodeFn : ByteArray → Except String α) (maxBytes : Nat := DEFAULT_MAX_ORPHAN_BYTES) :
    IO (Except GitError (Option (OrphanRecord α))) := do
  match ← readOrphanBytes repo refName blobPath maxBytes with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some (commitOid, blobOid, bytes)) =>
    match decodeFn bytes with
    | .error e => return .error (mapWireErr e)
    | .ok val =>
      return .ok (some {
        refName
        commitOid
        blobOid
        recordAddr := Address.b2m16Pure bytes
        value := val
      })

/-! ## 3. Canonical Typed Orphan-Ref Operations (Zero Duplicated Codecs!) -/

/-- Atomically write a canonical `E9 18` `IxDE.Wiki.WikiPageOp` to `refs/ixde/wiki` with CAS. -/
def writeWikiOpCas (repo : GitRepo) (expectedOld : Option GitOid) (op : WikiPageOp)
    (refName : String := REF_IXDE_WIKI) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) := do
  let bytes ← match op.encodeCanonical with
    | .ok bs => pure bs
    | .error e => return .error (mapWireErr e)
  writeOrphanBytesCas repo refName expectedOld "wiki-op.ixon" bytes
    s!"ixde/wiki: page={op.pageId} ts={op.lamportTs}" timestampSeconds

/-- Read and decode the canonical `E9 18` `IxDE.Wiki.WikiPageOp` from `refs/ixde/wiki`. -/
def readWikiOp (repo : GitRepo) (refName : String := REF_IXDE_WIKI) :
    IO (Except GitError (Option (OrphanRecord WikiPageOp))) :=
  readOrphanDecoded repo refName "wiki-op.ixon" WikiPageOp.decodeCanonical

/-- Atomically write a canonical `E9 19` `IxDE.Issues.IssueOp` to `refs/ixde/issues` with CAS. -/
def writeIssueOpCas (repo : GitRepo) (expectedOld : Option GitOid) (op : IssueOp)
    (refName : String := REF_IXDE_ISSUES) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) :=
  writeOrphanBytesCas repo refName expectedOld "issue-op.ixon" op.encodeCanonical
    s!"ixde/issues: author={op.author} ts={op.lamportTs}" timestampSeconds

/-- Read and decode the canonical `E9 19` `IxDE.Issues.IssueOp` from `refs/ixde/issues`. -/
def readIssueOp (repo : GitRepo) (refName : String := REF_IXDE_ISSUES) :
    IO (Except GitError (Option (OrphanRecord IssueOp))) :=
  readOrphanDecoded repo refName "issue-op.ixon" IssueOp.decodeCanonical

/-- Atomically write a canonical `E9 1A` `IxDE.Issues.Reviews.ReviewRecord` to `refs/ixde/issues`
    (or `refs/ixde/reviews`) with CAS. -/
def writeReviewRecordCas (repo : GitRepo) (expectedOld : Option GitOid) (rec_ : ReviewRecord)
    (refName : String := REF_IXDE_ISSUES) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) := do
  let bytes ← match rec_.encodeCanonical with
    | .ok bs => pure bs
    | .error e => return .error (mapWireErr e)
  writeOrphanBytesCas repo refName expectedOld "review-record.ixon" bytes
    s!"ixde/review: reviewer={rec_.reviewer} lane={rec_.targetLane} ts={rec_.lamportTs}"
    timestampSeconds

/-- Read and decode the canonical `E9 1A` `IxDE.Issues.Reviews.ReviewRecord` from `refs/ixde/issues`
    (or `refs/ixde/reviews`). -/
def readReviewRecord (repo : GitRepo) (refName : String := REF_IXDE_ISSUES) :
    IO (Except GitError (Option (OrphanRecord ReviewRecord))) :=
  readOrphanDecoded repo refName "review-record.ixon" ReviewRecord.decodeCanonical

/-- Atomically write a canonical `E9 0B` `IxDE.AgentM.EventsLogEnvelope` to
    `refs/ixde/agents/<agentId>` with CAS. -/
def writeAgentEventsCas (repo : GitRepo) (agentId : String) (expectedOld : Option GitOid)
    (env : EventsLogEnvelope) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) := do
  let refName ← match agentRef agentId with
    | .ok r => pure r
    | .error e => return .error e
  writeOrphanBytesCas repo refName expectedOld "events-log.ixon" env.encode
    s!"ixde/agent/{agentId}: entries={env.entries.length}" timestampSeconds

/-- Read and decode the canonical `E9 0B` `IxDE.AgentM.EventsLogEnvelope` from
    `refs/ixde/agents/<agentId>`. -/
def readAgentEvents (repo : GitRepo) (agentId : String) :
    IO (Except GitError (Option (OrphanRecord EventsLogEnvelope))) := do
  let refName ← match agentRef agentId with
    | .ok r => pure r
    | .error e => return .error e
  readOrphanDecoded repo refName "events-log.ixon" EventsLogEnvelope.decode

/-- Atomically write a canonical `EA 07` `IxDE.IxNS.EpochCheckpointV1` to `refs/ixde/ns` with CAS. -/
def writeNsCheckpointCas (repo : GitRepo) (expectedOld : Option GitOid) (cp : EpochCheckpointV1)
    (refName : String := REF_IXDE_NS) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) := do
  let bytes ← match cp.encodeCanonical with
    | .ok bs => pure bs
    | .error e => return .error (mapWireErr e)
  writeOrphanBytesCas repo refName expectedOld "epoch-checkpoint.ixon" bytes
    s!"ixde/ns: epoch={cp.epochSeq}" timestampSeconds

/-- Read and decode the canonical `EA 07` `IxDE.IxNS.EpochCheckpointV1` from `refs/ixde/ns`. -/
def readNsCheckpoint (repo : GitRepo) (refName : String := REF_IXDE_NS) :
    IO (Except GitError (Option (OrphanRecord EpochCheckpointV1))) :=
  readOrphanDecoded repo refName "epoch-checkpoint.ixon" EpochCheckpointV1.decodeCanonical

/-- Atomically write a canonical `E9 0B` `IxDE.Store.OpEntry` to `refs/ixde/op-log` with CAS,
    using fail-closed `encodeOpEntryChecked` (`P2-13`). -/
def writeOpEntryCas (repo : GitRepo) (expectedOld : Option GitOid) (op : OpEntry)
    (refName : String := REF_IXDE_OP_LOG) (timestampSeconds : Nat := 0) :
    IO (Except GitError OrphanWriteResult) := do
  let bytes ← match encodeOpEntryChecked op with
    | .ok bs => pure bs
    | .error se => return .error (.wireFormat s!"opEntry: {repr se}")
  writeOrphanBytesCas repo refName expectedOld "op-entry.ixon" bytes
    s!"ixde/op-log: seq={op.seq} {op.description}" timestampSeconds

/-- Read and decode the canonical `E9 0B` `IxDE.Store.OpEntry` from `refs/ixde/op-log`. -/
def readOpEntry (repo : GitRepo) (refName : String := REF_IXDE_OP_LOG) :
    IO (Except GitError (Option (OrphanRecord OpEntry))) :=
  readOrphanDecoded repo refName "op-entry.ixon" fun bs =>
    match decodeOpEntry bs with
    | some op => .ok op
    | none => .error "opEntry: invalid E9 0B OpEntry or opId digest mismatch"

/-- Atomically write a canonical `E9 0A` `IxDE.Store.WorkspaceRevision` to `refs/ixde/op-log`
    (or `refs/ixde/revs`) with CAS. -/
def writeWorkspaceRevisionCas (repo : GitRepo) (expectedOld : Option GitOid)
    (rev : WorkspaceRevision) (refName : String := REF_IXDE_OP_LOG)
    (timestampSeconds : Nat := 0) : IO (Except GitError OrphanWriteResult) :=
  writeOrphanBytesCas repo refName expectedOld "workspace-rev.ixon" rev.encode
    s!"ixde/rev: commit={hex128OfAddr rev.commitId}" timestampSeconds

/-- Read and decode the canonical `E9 0A` `IxDE.Store.WorkspaceRevision` from `refs/ixde/op-log`
    (or `refs/ixde/revs`). -/
def readWorkspaceRevision (repo : GitRepo) (refName : String := REF_IXDE_OP_LOG) :
    IO (Except GitError (Option (OrphanRecord WorkspaceRevision))) :=
  readOrphanDecoded repo refName "workspace-rev.ixon" WorkspaceRevision.decode

end IxDE.Git
