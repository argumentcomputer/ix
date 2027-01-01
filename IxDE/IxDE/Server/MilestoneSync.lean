import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.V7.WhirEnvelope
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.Store.WorkspaceRevision
import IxDE.AgentM.Wire
import IxDE.Wiki.Wire
import IxDE.TraceCert.Kernel
import IxDE.IxNS.Types
import IxDE.IxNS.Notary
import IxDE.Git.Plumbing
import IxDE.Git.ObjectStore
import IxDE.Git.OrphanRefs
import IxDE.Server.Proto
import IxDE.Server.Goals
import IxDE.Server.Fronts
import IxDE.Server.SpecAudit
import IxDE.Server.Unix

/-!
# `IxDE.Server.MilestoneSync` — Formally Verified Milestone Certification, PQ `IxNS` & 3B Git-Diet Sync Engine (Phase 4)

Implements the certified milestone sealing, post-quantum `IxNS` checkpointing, and real
`IxDE.Git` Class-Based 3B Git-Diet synchronization layer for `ixde-server` with **ZERO JSON**
and **ZERO Mathlib**:

1. **Pure Clean-Spec Milestone Audit Gate (`validateMilestoneClean` & `sealMilestoneAuth`):**
   - Refuses sealing whenever `unresolvedConflicts > 0` or `checks.isEmpty`.
   - Under `requireCleanSpecs = true`, refuses any declaration with `hasSorry = true` or
     `standardAxiomsOnly = false`.
   - Enforces owner-only milestone sealing (`actor.isOwner = true`).
2. **Deterministic `F8 03` `HostAdmissionReceipt` & `< 500 KiB` `CertiWHIR` (`F9 04`) Binding:**
   - Commits deterministically to `(frontId, epochSeq, commitId, preModuleAddr, specAuditRoot)`
     via `64 B` `B2M16` `claimDigest`.
   - Builds canonical `330 B` (`≥ 194 B`) `[0xF8, 0x03]` receipt bytes and a locked production
     `141 B` `F9 04 00 06` `Ix.Cert.V7.WhirEnvelopeHeader` (`logN=20, numCols=20, queryPowBits=28`)
     + payload, failing closed whenever total size exceeds `Ix.Cert.V7.whirMaxEnvelopeBytes` (`500 KiB`).
   - Encoded envelopes satisfy `IxDE.Wiki.Wire.isCertiWhirHeader` so `IxDE.Git.objectPut`
     classifies them as inlineable `ObjectClass.anchoredMilestoneProof` under 3B Git-Diet!
3. **Real Post-Quantum `SLH-DSA-BLAKE2b-256s` (`F9 20`) Monotonic `IxNS` `EA 07` Checkpoints:**
   - Lazily generates & persists a real OS-CSPRNG `BlackQuartz` (`F9 20`) notary keypair under
     `<homeDir>/ixns-notary/notary-slh-dsa.key` (`0600` mode, zero placeholder keys) and caches
     it in `MilestoneStore`.
   - Signs strictly monotonic hash-chained `EA 07` `EpochCheckpointV1` records and immediately
     verifies them through `IxDE.IxNS.ClientHwmTable.checkAndAdvance` + `IxDE.IxNS.mkPqSigVerifier`.
4. **Real `IxDE.Git` Class-Based 3B Git-Diet Sync & Verification (`syncMilestoneToGit`, `verifyGitMilestoneSync`):**
   - Initializes/opens a real SHA-256 + `reftable` Git repository and `LocalV10Hydrator`.
   - Stores `PreModule`, `F8 03` receipt, and `< 500 KiB` `F9 04` CertiWHIR envelope inline under
     `refs/ix/store/v1.0/objects`, while storing any `ObjectClass.buildCache` artifact strictly as
     a `152 B` `E9 03` `IXPT v1.0` pointer + `IxStore v10` chunk-verifiable payload.
   - Atomically updates orphan refs `refs/ixde/ns` (`EA 07`), `refs/ixde/revs` (`E9 0A`), and
     `refs/ixde/op-log` (`E9 0B`) via CAS, then passes real `git fsck --full --strict`.
5. **Machine-Checked Soundness Theorems (Standard Axioms Only):**
   - `validateMilestoneClean_rejects_conflicts`
   - `validateMilestoneClean_rejects_empty`
   - `validateMilestoneClean_rejects_sorry`
   - `validateMilestoneClean_rejects_custom_axiom`
   - `buildMilestoneWhirEnvelope_rejects_oversized`
   - `buildMilestoneWhirEnvelope_binds_claim`
   - `sealMilestoneAuth_rejects_nonOwner`

Zero JSON, zero Mathlib, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.MilestoneSync

open _root_.Ix
open _root_.Ix.Cert.V7
open _root_.Ix.Frontend.Elab.ImportBridge
open IxDE.Server.Proto
open IxDE.Server.Goals
open IxDE.Server.SpecAudit

/-! ## Section 1: Pure Clean-Spec Milestone Audit Gate & Authorization -/

/-- Audit summary of a single workspace declaration checked before sealing a milestone. -/
structure MilestoneDeclCheck where
  declName           : String
  hasSorry           : Bool
  standardAxiomsOnly : Bool
  ixonAddr?          : Option Address := none
  elabClaimDigest?   : Option Address := none
  deriving BEq, Repr, Inhabited

/-- Project a WYSIWYS `SpecAuditReport` directly into a `MilestoneDeclCheck`. -/
def MilestoneDeclCheck.ofSpecAuditReport (rep : SpecAuditReport) : MilestoneDeclCheck :=
  { declName := rep.declName
    hasSorry := rep.sorryStatus != "none" || rep.axioms.contains "sorryAx"
    standardAxiomsOnly := rep.elabOk && rep.standardAxiomsOnly && !rep.inConflict
    ixonAddr? := rep.ixonConstAddr?
    elabClaimDigest? := rep.elabClaimDigest? }

/-- Pure fail-closed authorization gate for sealing certified milestones:
    ONLY the server owner (`actor.isOwner = true`) may seal milestones and advance `IxNS`. -/
def sealMilestoneAuth (actor : Principal) (frontId : String) :
    Except (RpcErrorCode × String) Unit :=
  if !actor.isOwner then
    .error (.unauthorized,
      s!"actor '{actor.address}' is not authorized to seal milestone on front '{frontId}' (owner required)")
  else
    .ok ()

/-- Pure fail-closed clean-spec milestone audit gate:
    - Always rejects any unresolved semantic conflict (`unresolvedConflicts > 0`) with `.policyFailed`.
    - Always rejects an empty declaration set (`checks.isEmpty`) with `.policyFailed`.
    - When `requireCleanSpecs = true`, rejects any declaration with `hasSorry = true` or
      `standardAxiomsOnly = false` with `.policyFailed`. -/
def validateMilestoneClean (requireCleanSpecs : Bool) (unresolvedConflicts : Nat)
    (checks : List MilestoneDeclCheck) : Except (RpcErrorCode × String) Unit :=
  if unresolvedConflicts > 0 then
    .error (.policyFailed,
      s!"milestone refused: {unresolvedConflicts} unresolved semantic conflicts")
  else if checks.isEmpty then
    .error (.policyFailed, "milestone refused: workspace has no declarations to seal")
  else if requireCleanSpecs then
    match checks.find? (fun c => c.hasSorry) with
    | some bad =>
      .error (.policyFailed,
        s!"milestone refused: declaration '{bad.declName}' contains sorry")
    | none =>
      match checks.find? (fun c => !c.standardAxiomsOnly) with
      | some bad =>
        .error (.policyFailed,
          s!"milestone refused: declaration '{bad.declName}' uses non-standard axioms")
      | none => .ok ()
  else
    .ok ()

/-- Deterministic `64 B` `B2M16` commitment root over an ordered list of `MilestoneDeclCheck`s. -/
def computeSpecAuditRoot (checks : List MilestoneDeclCheck) : Address :=
  let payload : List UInt8 := checks.foldl (fun acc c =>
    acc ++
    IxDE.AgentM.Wire.encString c.declName ++
    [if c.hasSorry then 1 else 0, if c.standardAxiomsOnly then 1 else 0] ++
    IxDE.AgentM.Wire.encOpt IxDE.AgentM.Wire.encAddr64 c.ixonAddr? ++
    IxDE.AgentM.Wire.encOpt IxDE.AgentM.Wire.encAddr64 c.elabClaimDigest?) []
  Address.b2m16Pure (ByteArray.mk
    ("IXDE-MILESTONE-SPEC-AUDIT-ROOT-V0.7:".toUTF8.data.toList ++ payload).toArray)

/-- Audit all declarations in an `IxDE.Store` workspace and materialize its canonical binary
    `PreModule` bytes, returning `(commitId, preModuleAddr, preModuleBytes, unresolvedConflicts, checks)`. -/
def auditWorkspaceForMilestone (repo : IxDE.Store.IxStoreRepo) (wsName : String)
    (loaded? : Option LoadedImportEnv := none) :
    Except (RpcErrorCode × String)
      (Address × Address × ByteArray × Nat × List MilestoneDeclCheck) := do
  let some cid := IxDE.Store.findWorkspace repo wsName
    | throw (.laneNotFound, s!"milestone audit: unknown store workspace '{wsName}'")
  let entries := IxDE.Store.treeOfCommitId repo cid
  let mut conflicts : Nat := 0
  let mut decls : List IxDE.PreIxon.PreDecl := []
  let mut checks : List MilestoneDeclCheck := []
  for entry in entries do
    match entry.val with
    | .conflict _ _ =>
      conflicts := conflicts + 1
    | .resolved dh =>
      match IxDE.Store.findDecl repo dh with
      | none =>
        throw (.internalError,
          s!"milestone audit: missing PreDecl payload for '{entry.name}' in workspace '{wsName}'")
      | some d =>
        decls := decls ++ [d]
        match auditWorkspaceDecl repo wsName entry.name loaded? with
        | .ok rep =>
          checks := checks ++ [MilestoneDeclCheck.ofSpecAuditReport rep]
        | .error err =>
          checks := checks ++ [{
            declName := entry.name
            hasSorry := false
            standardAxiomsOnly := false
            ixonAddr? := none
            elabClaimDigest? := none
          }]
          let _ := err
  let sortedDecls := IxDE.Server.Fronts.topoSortPreDecls decls
  let preMod : IxDE.PreIxon.PreModule := { imports := [], decls := sortedDecls }
  let preModBytes := IxDE.PreIxon.encodePreModule preMod
  let preModAddr := Address.b2m16Pure preModBytes
  return (cid, preModAddr, preModBytes, conflicts, checks)

/-! ## Section 2: Deterministic `F8 03` `HostAdmissionReceipt` & `< 500 KiB` `CertiWHIR` (`F9 04`) Builder -/

/-- Pinned specification digest for Phase 4 milestone certification receipts and `CertiWHIR` headers. -/
def MILESTONE_SPEC_DIGEST : Address :=
  Address.b2m16Pure "IXDE-PHASE4-MILESTONE-CERT-V0.7".toUTF8

/-- Compute the deterministic `64 B` `B2M16` claim digest binding
    `(frontId, epochSeq, commitId, preModuleAddr, specAuditRoot)`. -/
def computeMilestoneClaimDigest (frontId : String) (epochSeq : Nat)
    (commitId preModuleAddr specAuditRoot : Address) : Address :=
  let preimage : List UInt8 :=
    "IXDE-MILESTONE-CLAIM-V0.7:".toUTF8.data.toList ++
    IxDE.AgentM.Wire.encString frontId ++
    IxDE.AgentM.Wire.encNatU64 epochSeq ++
    IxDE.AgentM.Wire.encAddr64 commitId ++
    IxDE.AgentM.Wire.encAddr64 preModuleAddr ++
    IxDE.AgentM.Wire.encAddr64 specAuditRoot
  Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- Build canonical binary `F8 03` `HostAdmissionReceipt` bytes (`330 B ≥ 194 B`, ZERO JSON):
    - `[0..2]`:     `[0xF8, 0x03]` (`Ix.TagRegistry.ObjectTag.hostAdmissionReceipt`)
    - `[2..66]`:    `MILESTONE_SPEC_DIGEST` (`64 B`)
    - `[66..130]`:  `claimDigest` (`64 B`)
    - `[130..194]`: `commitId` (`64 B`, aligned with `HostAdmissionReceipt.contentRoot`)
    - `[194..258]`: `preModuleAddr` (`64 B`)
    - `[258..322]`: `specAuditRoot` (`64 B`)
    - `[322..330]`: `declCount` (`u64` LE). -/
def buildMilestoneHostReceipt (claimDigest commitId preModuleAddr specAuditRoot : Address)
    (declCount : Nat) : ByteArray :=
  let raw : List UInt8 :=
    [0xF8, 0x03] ++
    IxDE.AgentM.Wire.encAddr64 MILESTONE_SPEC_DIGEST ++
    IxDE.AgentM.Wire.encAddr64 claimDigest ++
    IxDE.AgentM.Wire.encAddr64 commitId ++
    IxDE.AgentM.Wire.encAddr64 preModuleAddr ++
    IxDE.AgentM.Wire.encAddr64 specAuditRoot ++
    IxDE.AgentM.Wire.encNatU64 declCount
  ByteArray.mk raw.toArray

/-- Canonical 141-byte `F9 04 00 06` (`CertiWHIR` transparent, `IxVersion.current`) header
    at locked production geometry (`logN = 20, numCols = 20, queryPowBits = 28`),
    binding `claimDigest` into `claimDigest64` and `MILESTONE_SPEC_DIGEST` into `innerVkDigest64`. -/
def mkMilestoneWhirHeader (claimDigest : Address) : WhirEnvelopeHeader :=
  { zk := false
    preset := .v7J
    logN := 20
    queryPowBits := 28
    numCols := 20
    fixedOuterShape := true
    saltBytes := 0
    innerVkDigest64 := IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST
    claimDigest64 := IxDE.TraceCert.addressToDigest64 claimDigest }

/-- Build a canonical Option D2 `< 500 KiB` `F9 04` `CertiWHIR` milestone envelope binding
    `claimDigest` (`WhirEnvelopeHeader.encode true ++ witnessPayload`), failing closed with
    `.policyFailed` if the total encoded envelope exceeds `Ix.Cert.V7.whirMaxEnvelopeBytes`
    (`512,000 B` = `500 KiB`). The encoded prefix `[0xF9, 0x04, 0x00, 0x06]` satisfies
    `IxDE.Wiki.Wire.isCertiWhirHeader`, so `IxDE.Git.objectPut` classifies it as an inlineable
    `ObjectClass.anchoredMilestoneProof` under Class-Based 3B Git-Diet. -/
def buildMilestoneWhirEnvelope (claimDigest : Address) (witnessPayload : ByteArray) :
    Except (RpcErrorCode × String) (WhirEnvelopeHeader × ByteArray) :=
  let hdr := mkMilestoneWhirHeader claimDigest
  match hdr.encode true with
  | .error e =>
    .error (.internalError, s!"milestone CertiWHIR header encode failed: {repr e}")
  | .ok hdrBytes =>
    let full := hdrBytes ++ witnessPayload
    if full.size > whirMaxEnvelopeBytes then
      .error (.policyFailed,
        s!"milestone CertiWHIR envelope size {full.size} exceeds 500 KiB cap ({whirMaxEnvelopeBytes})")
    else
      .ok (hdr, full)

/-! ## Section 3: Monotonic `IxNS` `EA 07` `EpochCheckpointV1`, `MilestoneStore`, & Real PQ Notary -/

/-- Default deterministic `64 B` `B2M16` `zoneAid` for `ixde-server` milestones. -/
def defaultZoneAid : Address :=
  Address.b2m16Pure "ixde-server-zone".toUTF8

/-- Default deterministic `64 B` `B2M16` `genesisStateRoot` pinned across all epochs of `defaultZoneAid`. -/
def defaultZoneGenesisRoot : Address :=
  Address.b2m16Pure "ixde-server-zone-genesis".toUTF8

/-- Monotonic epoch increment (`prev + 1`). -/
def nextEpochSeq (prev : UInt64) : UInt64 :=
  prev + 1

/-- Complete record of one sealed certified milestone inside `ixde-server`. -/
structure MilestoneRecord where
  milestoneId           : Nat
  frontId               : String
  epochSeq              : UInt64
  commitId              : Address
  preModuleAddr         : Address
  specAuditRoot         : Address
  claimDigest           : Address
  hostReceiptBytes      : ByteArray
  whirEnvelopeBytes     : ByteArray
  whirEnvelopeAddr      : Address
  declCount             : Nat
  cleanSpecsVerified    : Bool
  nsCheckpoint          : IxDE.IxNS.EpochCheckpointV1
  nsCheckpointAddr      : Address
  gitSynced             : Bool := false
  gitRepoPath?          : Option String := none
  gitNsCommitOid?       : Option String := none
  gitRevCommitOid?      : Option String := none
  gitOpCommitOid?       : Option String := none
  gitCachePointerBytes? : Option Nat := none
  gitFsckOk             : Bool := false
  deriving Repr, Inhabited

/-- Canonical receipt returned by `syncMilestoneToGit`. -/
structure GitSyncReceipt where
  gitRepoPath         : String
  v10StorePath        : String
  objectFormat        : String
  refFormat           : String
  preModuleAddr       : Address
  preModuleInlined    : Bool
  hostReceiptAddr     : Address
  hostReceiptInlined  : Bool
  whirEnvelopeAddr    : Address
  whirEnvelopeInlined : Bool
  cacheAddr?          : Option Address := none
  cachePointerBytes?  : Option Nat := none
  storedObjectCount   : Nat
  nsCommitOid         : String
  revCommitOid        : String
  opCommitOid?        : Option String := none
  fsckOk              : Bool
  deriving BEq, Repr, Inhabited

/-- Verification report returned by `verifyGitMilestoneSync`. -/
structure GitVerifyReport where
  gitRepoPath          : String
  fsckOk               : Bool
  epochSeq             : UInt64
  nsCheckpointAddr     : Address
  pqSigVerified        : Bool
  workspaceRevCommitId : Address
  whirEnvelopeAddr     : Address
  whirHeaderValid      : Bool
  whirClaimDigest64Hex : String
  whirInlined          : Bool
  cacheHydrated        : Bool
  cacheAddr?           : Option Address := none
  cacheByteLen?        : Option Nat := none
  deriving BEq, Repr, Inhabited

/-- Persistent milestone ledger and monotonic `IxNS` HWM state held inside `ServerInner`. -/
structure MilestoneStore where
  milestones            : List MilestoneRecord := []
  nextMilestoneId       : Nat := 1
  zoneAid               : Address := defaultZoneAid
  genesisStateRoot      : Address := defaultZoneGenesisRoot
  latestEpochSeq        : UInt64 := 0
  latestCheckpointAddr? : Option Address := none
  hwmTable              : IxDE.IxNS.ClientHwmTable := {}
  notaryKeyReady        : Bool := false
  notaryKeyPair?        : Option IxDE.IxNS.PqKeyPair := none
  deriving Inhabited

namespace MilestoneStore

def empty : MilestoneStore := {}

def find? (st : MilestoneStore) (milestoneId : Nat) : Option MilestoneRecord :=
  st.milestones.find? (fun m => m.milestoneId == milestoneId)

def latest? (st : MilestoneStore) : Option MilestoneRecord :=
  st.milestones.reverse.head?

def forFront (st : MilestoneStore) (frontId : String) : List MilestoneRecord :=
  st.milestones.filter (fun m => m.frontId == frontId)

def notaryPubKey? (st : MilestoneStore) : Option ByteArray :=
  st.notaryKeyPair?.map (·.pk)

/-- Record a completed `GitSyncReceipt` onto `milestoneId` inside `MilestoneStore`. -/
def recordGitSync (st : MilestoneStore) (milestoneId : Nat)
    (receipt : GitSyncReceipt) : MilestoneStore :=
  { st with
    milestones := st.milestones.map fun m =>
      if m.milestoneId == milestoneId then
        { m with
          gitSynced := true
          gitRepoPath? := some receipt.gitRepoPath
          gitNsCommitOid? := some receipt.nsCommitOid
          gitRevCommitOid? := some receipt.revCommitOid
          gitOpCommitOid? := receipt.opCommitOid?
          gitCachePointerBytes? := receipt.cachePointerBytes?
          gitFsckOk := receipt.fsckOk }
      else
        m }

end MilestoneStore

/-- Construct the hash-chained `EA 07` `EpochCheckpointV1` binding this milestone's
    `claimDigest`, `commitId`, `whirEnvelopeAddr`, and `MILESTONE_SPEC_DIGEST`. -/
def buildMilestoneCheckpointDraft
    (zoneAid genesisStateRoot commitId claimDigest whirEnvelopeAddr : Address)
    (epochSeq : UInt64) (prevCheckpoint? : Option Address)
    (finality : IxDE.IxNS.FinalityProof) : IxDE.IxNS.EpochCheckpointV1 :=
  { version := 0x0006
    chainId := 1
    zoneAid
    epochSeq
    prevCheckpoint := prevCheckpoint?
    genesisStateRoot
    stateRoot := claimDigest
    envRoot := some commitId
    milestoneProofAddr := some whirEnvelopeAddr
    starkVkDigest := some MILESTONE_SPEC_DIGEST
    finality }

/-- Pure deterministic milestone sealing pipeline (owner auth → clean-spec gate →
    `F8 03` receipt → `< 500 KiB` `F9 04` CertiWHIR envelope → hash-chained monotonic `EA 07`
    checkpoint → optional `ClientHwmTable` verification & advance). -/
def sealMilestonePure
    (store : MilestoneStore)
    (actor : Principal)
    (frontId : String)
    (commitId preModuleAddr : Address)
    (unresolvedConflicts : Nat)
    (checks : List MilestoneDeclCheck)
    (signCheckpoint : IxDE.IxNS.EpochCheckpointV1 → Except (RpcErrorCode × String) IxDE.IxNS.EpochCheckpointV1)
    (requireCleanSpecs : Bool := true)
    (extraWitness : ByteArray := ByteArray.empty)
    (hwmVerify? : Option (IxDE.IxNS.PqSigVerifier × Option Address) := none) :
    Except (RpcErrorCode × String) (MilestoneStore × MilestoneRecord) := do
  sealMilestoneAuth actor frontId
  validateMilestoneClean requireCleanSpecs unresolvedConflicts checks
  let epochSeq := nextEpochSeq store.latestEpochSeq
  if epochSeq.toNat != store.latestEpochSeq.toNat + 1 then
    throw (.policyFailed, "milestone epochSeq overflow")
  let specAuditRoot := computeSpecAuditRoot checks
  let claimDigest := computeMilestoneClaimDigest frontId epochSeq.toNat
    commitId preModuleAddr specAuditRoot
  let hostReceiptBytes := buildMilestoneHostReceipt claimDigest commitId
    preModuleAddr specAuditRoot checks.length
  let witnessPayload := hostReceiptBytes ++ extraWitness
  let (_, whirEnvelopeBytes) ← buildMilestoneWhirEnvelope claimDigest witnessPayload
  let whirEnvelopeAddr := Address.b2m16Pure whirEnvelopeBytes
  let draftCp := buildMilestoneCheckpointDraft store.zoneAid store.genesisStateRoot
    commitId claimDigest whirEnvelopeAddr epochSeq store.latestCheckpointAddr?
    (.localSelfSigned default)
  let signedCp ← signCheckpoint draftCp
  let cpAddr ← match signedCp.address with
    | .ok a => .ok a
    | .error e => .error (.internalError, s!"milestone EA 07 address encode failed: {e}")
  let updatedHwm ← match hwmVerify? with
    | none => .ok store.hwmTable
    | some (verifyPq, expNotary?) =>
      match store.hwmTable.checkAndAdvance signedCp verifyPq expNotary? false with
      | .accepted tbl => .ok tbl
      | .rejectedInvalidSignature =>
        .error (.policyFailed, "IxNS HWM rejected invalid EA 07 PQ signature")
      | .rejectedUntrustedNotary _ _ =>
        .error (.policyFailed, "IxNS HWM rejected untrusted notary identity")
      | .rejectedBrokenChain reason =>
        .error (.policyFailed, s!"IxNS HWM broken epoch chain: {reason}")
      | .rejectedRollback seen prop =>
        .error (.policyFailed, s!"IxNS HWM rollback rejected ({prop} < {seen})")
      | .equivocationDetected _ =>
        .error (.policyFailed, "IxNS HWM equivocation detected")
  let rec_ : MilestoneRecord := {
    milestoneId := store.nextMilestoneId
    frontId
    epochSeq
    commitId
    preModuleAddr
    specAuditRoot
    claimDigest
    hostReceiptBytes
    whirEnvelopeBytes
    whirEnvelopeAddr
    declCount := checks.length
    cleanSpecsVerified := requireCleanSpecs
    nsCheckpoint := signedCp
    nsCheckpointAddr := cpAddr
  }
  let store' : MilestoneStore := {
    store with
    milestones := store.milestones ++ [rec_]
    nextMilestoneId := store.nextMilestoneId + 1
    latestEpochSeq := epochSeq
    latestCheckpointAddr? := some cpAddr
    hwmTable := updatedHwm
  }
  return (store', rec_)

/-- Canonical `0600` secret key file path for the server's real `SLH-DSA-BLAKE2b-256s` (`F9 20`)
    notary keypair under `<homeDir>/ixns-notary/`. -/
def notaryKeyFilePath (homeDir : System.FilePath) : System.FilePath :=
  homeDir / "ixns-notary" / "notary-slh-dsa.key"

/-- Lazily load or generate a real OS-CSPRNG `SLH-DSA-BLAKE2b-256s` (`F9 20` `BlackQuartz`)
    notary keypair under `<homeDir>/ixns-notary/` (mode `0600`, zero placeholder keys!),
    reusing `cached?` in memory whenever already loaded. -/
def loadOrCreateNotaryKeyPair (homeDir : System.FilePath)
    (cached? : Option IxDE.IxNS.PqKeyPair := none) :
    IO (Except (RpcErrorCode × String) IxDE.IxNS.PqKeyPair) := do
  if let some kp := cached? then
    match kp.validate with
    | .ok () => return .ok kp
    | .error e => return .error (.internalError, s!"cached notary keypair invalid: {e}")
  let notaryDir := homeDir / "ixns-notary"
  try
    IO.FS.createDirAll notaryDir
    IxDE.Server.Unix.ensurePrivateDir notaryDir.toString
  catch e =>
    return .error (.internalError, s!"failed to prepare ixns-notary dir: {e}")
  let keyPath := notaryKeyFilePath homeDir
  if ← keyPath.pathExists then
    match ← IxDE.IxNS.loadNotaryKeyFile keyPath with
    | .ok kp => return .ok kp
    | .error e => return .error (.internalError, s!"failed to load PQ notary keyfile: {e}")
  else
    let entBytes := IxDE.IxNS.SigAlg.slhDsaBlake2b256s.keygenEntropyBytes
    let entropy ← match ← IxDE.IxNS.readOsCsprngBytes entBytes with
      | .ok b => pure b
      | .error e => return .error (.internalError, s!"OS CSPRNG keygen failed: {e}")
    let kp ← match IxDE.IxNS.pqKeygenFromEntropy .slhDsaBlake2b256s entropy with
      | .ok k => pure k
      | .error e => return .error (.internalError, s!"SLH-DSA-BLAKE2b-256s keygen failed: {e}")
    match ← IxDE.IxNS.saveNotaryKeyFile0600 keyPath kp with
    | .ok () => return .ok kp
    | .error e => return .error (.internalError, s!"failed to persist 0600 PQ notary keyfile: {e}")

/-- End-to-end PQ-notarized milestone sealing:
    1. Runs owner auth, clean-spec gate, `F8 03` receipt, and `< 500 KiB` `F9 04` CertiWHIR
       envelope checks fail-closed BEFORE any keygen/signing I/O.
    2. Loads or generates a real OS-CSPRNG `SLH-DSA-BLAKE2b-256s` (`F9 20`) keypair at
       `<homeDir>/ixns-notary/notary-slh-dsa.key` (reusing cached keypair from `store`).
    3. Signs the strictly monotonic, hash-chained `EA 07` `EpochCheckpointV1` with 32 bytes of
       fresh OS-CSPRNG hedging entropy via `IxDE.IxNS.pqSignWithEntropy`.
    4. Immediately verifies the signed `EA 07` checkpoint through
       `IxDE.IxNS.ClientHwmTable.checkAndAdvance` + `IxDE.IxNS.mkPqSigVerifier`! -/
def sealMilestoneWithPqNotary
    (homeDir : System.FilePath)
    (store : MilestoneStore)
    (actor : Principal)
    (frontId : String)
    (commitId preModuleAddr : Address)
    (unresolvedConflicts : Nat)
    (checks : List MilestoneDeclCheck)
    (requireCleanSpecs : Bool := true)
    (extraWitness : ByteArray := ByteArray.empty) :
    IO (Except (RpcErrorCode × String) (MilestoneStore × MilestoneRecord)) := do
  -- Fail closed on authorization, clean-spec policy, and envelope bounds before any PQ I/O.
  match sealMilestoneAuth actor frontId with
  | .error e => return .error e
  | .ok () => pure ()
  match validateMilestoneClean requireCleanSpecs unresolvedConflicts checks with
  | .error e => return .error e
  | .ok () => pure ()
  let epochSeq := nextEpochSeq store.latestEpochSeq
  let specAuditRoot := computeSpecAuditRoot checks
  let claimDigest := computeMilestoneClaimDigest frontId epochSeq.toNat
    commitId preModuleAddr specAuditRoot
  let hostReceiptBytes := buildMilestoneHostReceipt claimDigest commitId
    preModuleAddr specAuditRoot checks.length
  match buildMilestoneWhirEnvelope claimDigest (hostReceiptBytes ++ extraWitness) with
  | .error e => return .error e
  | .ok _ => pure ()
  let kp ← match ← loadOrCreateNotaryKeyPair homeDir store.notaryKeyPair? with
    | .ok k => pure k
    | .error e => return .error e
  let optRand ← match ← IxDE.IxNS.readOsCsprngBytes 32 with
    | .ok r => pure r
    | .error e => return .error (.internalError, s!"OS CSPRNG optRand failed: {e}")
  let signFn (cpDraft : IxDE.IxNS.EpochCheckpointV1) :
      Except (RpcErrorCode × String) IxDE.IxNS.EpochCheckpointV1 := do
    let dig ← match cpDraft.signingDigest with
      | .ok d => .ok d
      | .error e => .error (.internalError, s!"milestone EA 07 signingDigest failed: {e}")
    let sig ← match IxDE.IxNS.pqSignWithEntropy kp dig optRand with
      | .ok s => .ok s
      | .error e => .error (.internalError, s!"SLH-DSA-BLAKE2b-256s sign failed: {e}")
    return { cpDraft with finality := .singleNotary kp.keyAddr sig }
  let verifyPq := IxDE.IxNS.mkPqSigVerifier fun a =>
    if a == kp.keyAddr then some kp.pk else none
  match sealMilestonePure store actor frontId commitId preModuleAddr unresolvedConflicts
      checks signFn requireCleanSpecs extraWitness (some (verifyPq, some kp.keyAddr)) with
  | .error e => return .error e
  | .ok (store', rec_) =>
    return .ok ({ store' with notaryKeyReady := true, notaryKeyPair? := some kp }, rec_)

/-! ## Section 4: Real `IxDE.Git` Class-Based 3B Git-Diet Sync & Verification -/

private def mapGitErr (ctx : String) (e : IxDE.Git.GitError) : RpcErrorCode × String :=
  match e with
  | .integrityMismatch _ _ _
  | .b2m16VerificationFailed _ _ _
  | .invalidPointer _ => (.policyFailed, s!"{ctx}: {e}")
  | _ => (.internalError, s!"{ctx}: {e}")

private def openOrInitGitRepo (gitDir : System.FilePath) : IO (Except IxDE.Git.GitError IxDE.Git.GitRepo) := do
  match ← IxDE.Git.openRepo gitDir with
  | .ok repo => return .ok repo
  | .error _ => IxDE.Git.initRepo gitDir .sha256 .reftable

/-- Synchronize a sealed `MilestoneRecord` into a real SHA-256 + `reftable` Git repository
    and `LocalV10Hydrator` store under Class-Based 3B Git-Diet:
    1. Initializes (or opens) the SHA-256 + `reftable` Git repo at `gitDir` and `LocalV10Hydrator`
       at `v10Dir`.
    2. Stores under `refs/ix/store/v1.0/objects` (`InlineProofsPolicy.anchored`):
       - `preModuleBytes` (`ObjectKind.preIxon`, `ObjectClass.metadata`) → inline (`≤ 64 KiB`)
       - `ms.hostReceiptBytes` (`ObjectKind.claim`, `ObjectClass.smallReceipt`) → inline
       - `ms.whirEnvelopeBytes` (`ObjectKind.proof`, `ObjectClass.anchoredMilestoneProof`) →
         inline `< 500 KiB` `F9 04` CertiWHIR proof
       - Optional `cacheSampleBytes?` (`ObjectKind.cache`, `ObjectClass.buildCache`) → ALWAYS
         stored as exact `152 B` `E9 03` `IXPT v1.0` pointer + `LocalV10Hydrator` v10 payload!
    3. Atomically commits canonical binary orphan refs via CAS (`readRef` → `write*Cas`):
       - `refs/ixde/ns` ← `ms.nsCheckpoint` (`EA 07` `EpochCheckpointV1`)
       - `refs/ixde/revs` ← `WorkspaceRevision` (`E9 0A`)
       - `refs/ixde/op-log` ← `opEntry` (`E9 0B`, when provided)
    4. Runs real `git fsck --full --strict` (`IxDE.Git.fsck`) before returning `GitSyncReceipt`. -/
def syncMilestoneToGit
    (gitDir v10Dir : System.FilePath)
    (ms : MilestoneRecord)
    (preModuleBytes : ByteArray)
    (opEntry? : Option IxDE.Store.OpEntry := none)
    (cacheSampleBytes? : Option ByteArray := none)
    (changeId? : Option Address := none)
    (parentCommits : List Address := []) :
    IO (Except (RpcErrorCode × String) GitSyncReceipt) := do
  if !IxDE.Wiki.Wire.isCertiWhirHeader ms.whirEnvelopeBytes then
    return .error (.policyFailed,
      "syncMilestoneToGit: milestone proof missing valid production F9 04/05 CertiWHIR header")
  let repo ← match ← openOrInitGitRepo gitDir with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "git init/open" e)
  try
    IO.FS.createDirAll v10Dir
  catch e =>
    return .error (.internalError, s!"syncMilestoneToGit: create v10Dir failed: {e}")
  let localStore : IxDE.Git.LocalV10Hydrator := { storeDir := v10Dir }

  -- 1. Store PreModule (`preIxon`, `metadata`), F8 03 receipt (`claim`, `smallReceipt`),
  --    and < 500 KiB F9 04 CertiWHIR envelope (`proof`, `anchoredMilestoneProof`).
  let outPre ← match ← IxDE.Git.objectPutWithStore repo preModuleBytes
      .preIxon .metadata localStore .anchored with
    | .ok o => pure o
    | .error e => return .error (mapGitErr "objectPut preModule" e)
  let outReceipt ← match ← IxDE.Git.objectPutWithStore repo ms.hostReceiptBytes
      .claim .smallReceipt localStore .anchored with
    | .ok o => pure o
    | .error e => return .error (mapGitErr "objectPut hostReceipt" e)
  let outWhir ← match ← IxDE.Git.objectPutWithStore repo ms.whirEnvelopeBytes
      .proof .anchoredMilestoneProof localStore .anchored with
    | .ok o => pure o
    | .error e => return .error (mapGitErr "objectPut whirEnvelope" e)
  if outWhir.isPointer then
    return .error (.policyFailed,
      "syncMilestoneToGit: < 500 KiB F9 04 milestone proof unexpectedly downgraded to pointer")

  -- 2. Optional buildCache artifact: MUST become exact 152 B IXPT v1.0 pointer + LocalV10Hydrator!
  let (cacheAddr?, cachePtrBytes?, storedCount) ← match cacheSampleBytes? with
    | none => pure (none, none, 3)
    | some cacheBytes =>
      match ← IxDE.Git.objectPutWithStore repo cacheBytes
          .cache .buildCache localStore .anchored with
      | .error e => return .error (mapGitErr "objectPut buildCache" e)
      | .ok (.inline _ _) =>
        return .error (.policyFailed,
          "3B Git-Diet violation: ObjectClass.buildCache must NEVER be inlined in Git")
      | .ok (.pointer addr ptrBlobOid _ _) =>
        let ptrSz ← match ← IxDE.Git.blobSize repo ptrBlobOid with
          | .ok sz => pure sz
          | .error e => return .error (mapGitErr "blobSize buildCache pointer" e)
        if ptrSz != IxDE.Git.IXPT_V10_BASE_LEN then
          return .error (.policyFailed,
            s!"3B Git-Diet violation: zero-hint IXPT v1.0 pointer size {ptrSz} != {IxDE.Git.IXPT_V10_BASE_LEN}")
        pure (some addr, some ptrSz, 4)

  -- 3. Atomic CAS orphan ref commits: refs/ixde/ns (EA 07), refs/ixde/revs (E9 0A),
  --    and optional refs/ixde/op-log (E9 0B).
  let oldNs ← match ← IxDE.Git.readRef repo IxDE.Git.REF_IXDE_NS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "readRef refs/ixde/ns" e)
  let nsRes ← match ← IxDE.Git.writeNsCheckpointCas repo oldNs ms.nsCheckpoint IxDE.Git.REF_IXDE_NS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "writeNsCheckpointCas" e)

  let wsRev : IxDE.Store.WorkspaceRevision := {
    commitId := ms.commitId
    changeId := changeId?.getD ms.commitId
    predecessors := []
    parents := parentCommits
    forkBase := none
    envRoot := ms.commitId
    preTreeAddr := outPre.address
    nameMapAddr := ms.specAuditRoot
    claimCtxHash := some ms.claimDigest
    evidenceAddr := some outWhir.address
  }
  let oldRev ← match ← IxDE.Git.readRef repo IxDE.Git.REF_IXDE_REVS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "readRef refs/ixde/revs" e)
  let revRes ← match ← IxDE.Git.writeWorkspaceRevisionCas repo oldRev wsRev IxDE.Git.REF_IXDE_REVS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "writeWorkspaceRevisionCas" e)

  let opCommitOid? ← match opEntry? with
    | none => pure none
    | some op =>
      let oldOp ← match ← IxDE.Git.readRef repo IxDE.Git.REF_IXDE_OP_LOG with
        | .ok r => pure r
        | .error e => return .error (mapGitErr "readRef refs/ixde/op-log" e)
      let opRes ← match ← IxDE.Git.writeOpEntryCas repo oldOp op IxDE.Git.REF_IXDE_OP_LOG with
        | .ok r => pure r
        | .error e => return .error (mapGitErr "writeOpEntryCas" e)
      pure (some opRes.commitOid.toHex)

  -- 4. Real `git fsck --full --strict` verification.
  match ← IxDE.Git.fsck repo with
  | .error e => return .error (mapGitErr "git fsck --full --strict" e)
  | .ok () => pure ()

  return .ok {
    gitRepoPath := gitDir.toString
    v10StorePath := v10Dir.toString
    objectFormat := repo.objectFormat.asGitArg
    refFormat := repo.refFormat.asGitArg
    preModuleAddr := outPre.address
    preModuleInlined := !outPre.isPointer
    hostReceiptAddr := outReceipt.address
    hostReceiptInlined := !outReceipt.isPointer
    whirEnvelopeAddr := outWhir.address
    whirEnvelopeInlined := !outWhir.isPointer
    cacheAddr?
    cachePointerBytes? := cachePtrBytes?
    storedObjectCount := storedCount
    nsCommitOid := nsRes.commitOid.toHex
    revCommitOid := revRes.commitOid.toHex
    opCommitOid?
    fsckOk := true
  }

/-- Independently verify a Git-synced milestone repository end-to-end:
    1. Opens `gitDir` and runs real `git fsck --full --strict`.
    2. Reads & decodes `refs/ixde/ns` (`EA 07`), verifies `cp.epochSeq == expectedEpoch`,
       `cp.milestoneProofAddr == some expectedWhirAddr`, and (when `notaryPubKey?` is given)
       real `SLH-DSA` PQ signature verification via `mkPqSigVerifier`.
    3. Reads & decodes `refs/ixde/revs` (`E9 0A`) and verifies `rev.evidenceAddr == some expectedWhirAddr`.
    4. Reads & verifies `expectedWhirAddr` from `refs/ix/store/v1.0/objects` (`objectGetEntry`),
       confirming `F9 04` CertiWHIR header, `WhirEnvelopeHeader.decode`, exact `B2M16` digest match,
       and `hdr.claimDigest64 == addressToDigest64 cp.stateRoot`.
    5. When `expectedCacheAddr? = some ca`, verifies `ca` is stored as a `152 B` `IXPT v1.0`
       `buildCache` pointer and hydrates it via `LocalV10Hydrator`, confirming bit-exact streaming
       `16 KiB` `B2M16` verification! -/
def verifyGitMilestoneSync
    (gitDir v10Dir : System.FilePath)
    (expectedEpoch : UInt64)
    (expectedWhirAddr : Address)
    (expectedCacheAddr? : Option Address := none)
    (notaryPubKey? : Option ByteArray := none) :
    IO (Except (RpcErrorCode × String) GitVerifyReport) := do
  let repo ← match ← IxDE.Git.openRepo gitDir with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "git openRepo" e)
  match ← IxDE.Git.fsck repo with
  | .error e => return .error (mapGitErr "git fsck --full --strict" e)
  | .ok () => pure ()

  -- Verify refs/ixde/ns (EA 07)
  let nsRec? ← match ← IxDE.Git.readNsCheckpoint repo IxDE.Git.REF_IXDE_NS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "readNsCheckpoint" e)
  let some nsRec := nsRec?
    | return .error (.policyFailed, "verifyGitMilestoneSync: missing refs/ixde/ns checkpoint")
  let cp := nsRec.value
  if cp.epochSeq != expectedEpoch then
    return .error (.policyFailed,
      s!"verifyGitMilestoneSync: refs/ixde/ns epochSeq {cp.epochSeq} != expected {expectedEpoch}")
  if cp.milestoneProofAddr != some expectedWhirAddr then
    return .error (.policyFailed,
      "verifyGitMilestoneSync: refs/ixde/ns milestoneProofAddr does not match expectedWhirAddr")
  let pqSigVerified ← match notaryPubKey? with
    | none => pure false
    | some pk =>
      let expectedAid := IxDE.IxNS.pkToKeyAddr pk
      let verifyPq := IxDE.IxNS.mkPqSigVerifier fun a =>
        if a == expectedAid then some pk else none
      match IxDE.IxNS.EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp with
      | some nAid =>
        if nAid != expectedAid then
          return .error (.policyFailed,
            "verifyGitMilestoneSync: refs/ixde/ns notaryAid does not match notaryPubKey")
        pure true
      | none =>
        return .error (.policyFailed,
          "verifyGitMilestoneSync: refs/ixde/ns EA 07 PQ signature verification failed")

  -- Verify refs/ixde/revs (E9 0A)
  let revRec? ← match ← IxDE.Git.readWorkspaceRevision repo IxDE.Git.REF_IXDE_REVS with
    | .ok r => pure r
    | .error e => return .error (mapGitErr "readWorkspaceRevision" e)
  let some revRec := revRec?
    | return .error (.policyFailed, "verifyGitMilestoneSync: missing refs/ixde/revs revision")
  if revRec.value.evidenceAddr != some expectedWhirAddr then
    return .error (.policyFailed,
      "verifyGitMilestoneSync: refs/ixde/revs evidenceAddr does not match expectedWhirAddr")

  -- Verify expectedWhirAddr in refs/ix/store/v1.0/objects
  let localStore : IxDE.Git.LocalV10Hydrator := { storeDir := v10Dir }
  let whirEntry? ← match ← IxDE.Git.objectGetEntry repo expectedWhirAddr with
    | .ok e => pure e
    | .error e => return .error (mapGitErr "objectGetEntry whir" e)
  let (whirBytes, whirInlined) ← match whirEntry? with
    | none =>
      return .error (.policyFailed,
        "verifyGitMilestoneSync: expectedWhirAddr absent from refs/ix/store/v1.0/objects")
    | some (.inline bs) => pure (bs, true)
    | some (.pointer ptr) =>
      match ← IxDE.Git.hydrateVerified ptr localStore.toHydrator with
      | .ok bs => pure (bs, false)
      | .error e => return .error (mapGitErr "hydrateVerified whir" e)
  if Address.b2m16Pure whirBytes != expectedWhirAddr then
    return .error (.policyFailed,
      "verifyGitMilestoneSync: CertiWHIR B2M16 digest mismatch")
  if !IxDE.Wiki.Wire.isCertiWhirHeader whirBytes then
    return .error (.policyFailed,
      "verifyGitMilestoneSync: milestone proof failed F9 04/05 CertiWHIR header check")
  let whirHdr ← match WhirEnvelopeHeader.decode whirBytes true true with
    | .ok h => pure h
    | .error e =>
      return .error (.policyFailed,
        s!"verifyGitMilestoneSync: WhirEnvelopeHeader.decode failed: {repr e}")
  if whirHdr.claimDigest64 != IxDE.TraceCert.addressToDigest64 cp.stateRoot then
    return .error (.policyFailed,
      "verifyGitMilestoneSync: CertiWHIR claimDigest64 does not match EA 07 checkpoint stateRoot")

  -- Verify optional 152 B IXPT v1.0 buildCache pointer + streaming B2M16 hydration
  let (cacheHydrated, cacheByteLen?) ← match expectedCacheAddr? with
    | none => pure (false, none)
    | some ca =>
      let cacheEntry? ← match ← IxDE.Git.objectGetEntry repo ca with
        | .ok e => pure e
        | .error e => return .error (mapGitErr "objectGetEntry cache" e)
      match cacheEntry? with
      | none =>
        return .error (.policyFailed,
          "verifyGitMilestoneSync: expectedCacheAddr absent from refs/ix/store/v1.0/objects")
      | some (.inline _) =>
        return .error (.policyFailed,
          "verifyGitMilestoneSync: 3B Git-Diet violation — buildCache found inline instead of IXPT v1.0 pointer")
      | some (.pointer ptr) =>
        if ptr.objectClass != .buildCache then
          return .error (.policyFailed,
            "verifyGitMilestoneSync: expected ObjectClass.buildCache on IXPT v1.0 pointer")
        let hydrated ← match ← IxDE.Git.hydrateVerified ptr localStore.toHydrator with
          | .ok bs => pure bs
          | .error e => return .error (mapGitErr "hydrateVerified buildCache" e)
        if Address.b2m16Pure hydrated != ca then
          return .error (.policyFailed,
            "verifyGitMilestoneSync: hydrated buildCache B2M16 digest mismatch")
        pure (true, some hydrated.size)

  return .ok {
    gitRepoPath := gitDir.toString
    fsckOk := true
    epochSeq := cp.epochSeq
    nsCheckpointAddr := nsRec.recordAddr
    pqSigVerified
    workspaceRevCommitId := revRec.value.commitId
    whirEnvelopeAddr := expectedWhirAddr
    whirHeaderValid := true
    whirClaimDigest64Hex := whirHdr.claimDigest64.toHex
    whirInlined
    cacheHydrated
    cacheAddr? := expectedCacheAddr?
    cacheByteLen?
  }

/-! ## Section 5: Machine-Checked Soundness & Binding Theorems (Standard Axioms Only) -/

/-- **Theorem 1:** `validateMilestoneClean` ALWAYS fails closed with `.policyFailed` whenever
    there is at least one unresolved semantic conflict (`unresolvedConflicts > 0`), regardless
    of `requireCleanSpecs`. -/
theorem validateMilestoneClean_rejects_conflicts
    (requireCleanSpecs : Bool) (unresolvedConflicts : Nat) (checks : List MilestoneDeclCheck)
    (hconf : unresolvedConflicts > 0) :
    ∃ msg, validateMilestoneClean requireCleanSpecs unresolvedConflicts checks =
      .error (.policyFailed, msg) := by
  refine ⟨s!"milestone refused: {unresolvedConflicts} unresolved semantic conflicts", ?_⟩
  unfold validateMilestoneClean
  simp [hconf]

/-- **Theorem 2:** `validateMilestoneClean` ALWAYS fails closed with `.policyFailed` when
    the workspace has no declarations to seal (`checks = []`). -/
theorem validateMilestoneClean_rejects_empty
    (requireCleanSpecs : Bool) (unresolvedConflicts : Nat) :
    ∃ msg, validateMilestoneClean requireCleanSpecs unresolvedConflicts [] =
      .error (.policyFailed, msg) := by
  unfold validateMilestoneClean
  by_cases hc : unresolvedConflicts > 0
  · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hc, ↓reduceIte, List.isEmpty_nil]; exact ⟨_, rfl⟩

/-- **Theorem 3:** Under `requireCleanSpecs = true`, ANY declaration carrying `hasSorry = true`
    unconditionally causes `validateMilestoneClean` to fail closed with `.policyFailed`. -/
theorem validateMilestoneClean_rejects_sorry
    (unresolvedConflicts : Nat) (checks : List MilestoneDeclCheck)
    (c : MilestoneDeclCheck) (hmem : c ∈ checks) (hsorry : c.hasSorry = true) :
    ∃ msg, validateMilestoneClean true unresolvedConflicts checks =
      .error (.policyFailed, msg) := by
  unfold validateMilestoneClean
  by_cases hc : unresolvedConflicts > 0
  · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hne : checks.isEmpty = false := by
      cases checks with
      | nil => cases hmem
      | cons _ _ => rfl
    simp only [hc, ↓reduceIte, hne, Bool.false_eq_true]
    cases hf : checks.find? (fun x => x.hasSorry) with
    | some bad => exact ⟨_, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf c hmem
      simp [hsorry] at hnone

/-- **Theorem 4:** Under `requireCleanSpecs = true`, ANY declaration using a non-standard axiom
    (`standardAxiomsOnly = false`) unconditionally causes `validateMilestoneClean` to fail closed
    with `.policyFailed`. -/
theorem validateMilestoneClean_rejects_custom_axiom
    (unresolvedConflicts : Nat) (checks : List MilestoneDeclCheck)
    (c : MilestoneDeclCheck) (hmem : c ∈ checks) (hstd : c.standardAxiomsOnly = false) :
    ∃ msg, validateMilestoneClean true unresolvedConflicts checks =
      .error (.policyFailed, msg) := by
  unfold validateMilestoneClean
  by_cases hc : unresolvedConflicts > 0
  · simp only [hc, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hne : checks.isEmpty = false := by
      cases checks with
      | nil => cases hmem
      | cons _ _ => rfl
    simp only [hc, ↓reduceIte, hne, Bool.false_eq_true]
    cases hf1 : checks.find? (fun x => x.hasSorry) with
    | some bad => exact ⟨_, rfl⟩
    | none =>
      cases hf2 : checks.find? (fun x => !x.standardAxiomsOnly) with
      | some bad => exact ⟨_, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf2 c hmem
        simp [hstd] at hnone

private def milestoneWhirHeaderPrefix : ByteArray :=
  let out := Ix.TagRegistry.encodeHeader Ix.TagRegistry.ObjectTag.certiWhirV7_128 Ix.IxVersion.current
    |>.push ExtDegree.fp5.byte
    |>.push WhirEnvelopePreset.v7J.code
  pushWhirU16LE out (20 : Nat).toUInt16
    |>.push (28 : Nat).toUInt8
    |>.push (20 : Nat).toUInt8
    |>.push 0x01
    |>.push whirEnvelopeVersion
    |>.push 0

private theorem milestoneWhirHeaderPrefix_size : milestoneWhirHeaderPrefix.size = 13 := by
  decide

private theorem mkMilestoneWhirHeader_encode_eq (claimDigest : Address) :
    (mkMilestoneWhirHeader claimDigest).encode true =
      .ok (milestoneWhirHeaderPrefix ++
           (IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST).toBytes ++
           (IxDE.TraceCert.addressToDigest64 claimDigest).toBytes) := by
  unfold mkMilestoneWhirHeader WhirEnvelopeHeader.encode milestoneWhirHeaderPrefix
  rfl

private theorem mkMilestoneWhirHeader_encode_size (claimDigest : Address) :
    (milestoneWhirHeaderPrefix ++
     (IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST).toBytes ++
     (IxDE.TraceCert.addressToDigest64 claimDigest).toBytes).size = whirHeaderLen := by
  rw [ByteArray.size_append, ByteArray.size_append, milestoneWhirHeaderPrefix_size,
    Ix.Crypto.Blake2b512.Digest64.toBytes_size, Ix.Crypto.Blake2b512.Digest64.toBytes_size]
  rfl

/-- **Theorem 5:** `buildMilestoneWhirEnvelope` ALWAYS fails closed with `.policyFailed` whenever
    the resulting envelope exceeds `Ix.Cert.V7.whirMaxEnvelopeBytes` (`500 KiB` = `512,000 B`). -/
theorem buildMilestoneWhirEnvelope_rejects_oversized
    (claimDigest : Address) (witnessPayload : ByteArray)
    (hover : witnessPayload.size + whirHeaderLen > whirMaxEnvelopeBytes) :
    ∃ msg, buildMilestoneWhirEnvelope claimDigest witnessPayload =
      .error (.policyFailed, msg) := by
  unfold buildMilestoneWhirEnvelope
  dsimp only
  rw [mkMilestoneWhirHeader_encode_eq]
  dsimp only
  have hsz :
      ((milestoneWhirHeaderPrefix ++
        (IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST).toBytes ++
        (IxDE.TraceCert.addressToDigest64 claimDigest).toBytes) ++ witnessPayload).size >
      whirMaxEnvelopeBytes := by
    rw [ByteArray.size_append, mkMilestoneWhirHeader_encode_size]
    omega
  simp only [hsz, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **Theorem 6:** Every accepted envelope from `buildMilestoneWhirEnvelope` binds
    `hdr.claimDigest64 = addressToDigest64 claimDigest`, pins `innerVkDigest64`,
    locks production `F9 04` geometry (`logN = 20, numCols = 20, queryPowBits = 28`),
    and satisfies `envBytes.size ≤ whirMaxEnvelopeBytes` (`≤ 500 KiB`). -/
theorem buildMilestoneWhirEnvelope_binds_claim
    (claimDigest : Address) (witnessPayload : ByteArray)
    (hdr : WhirEnvelopeHeader) (envBytes : ByteArray)
    (hok : buildMilestoneWhirEnvelope claimDigest witnessPayload = .ok (hdr, envBytes)) :
    hdr.claimDigest64 = IxDE.TraceCert.addressToDigest64 claimDigest ∧
    hdr.innerVkDigest64 = IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST ∧
    hdr.zk = false ∧
    hdr.logN = 20 ∧
    hdr.numCols = 20 ∧
    hdr.queryPowBits = 28 ∧
    envBytes.size ≤ whirMaxEnvelopeBytes := by
  unfold buildMilestoneWhirEnvelope at hok
  dsimp only at hok
  rw [mkMilestoneWhirHeader_encode_eq] at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hle
    cases hok
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.not_lt.mp hle⟩

/-- **Theorem 7:** Non-owner callers are unconditionally refused milestone sealing with `.unauthorized`. -/
theorem sealMilestoneAuth_rejects_nonOwner
    (actor : Principal) (frontId : String)
    (hnot : actor.isOwner = false) :
    ∃ msg, sealMilestoneAuth actor frontId = .error (.unauthorized, msg) := by
  refine ⟨s!"actor '{actor.address}' is not authorized to seal milestone on front '{frontId}' (owner required)", ?_⟩
  unfold sealMilestoneAuth
  simp [hnot]

/-- Bonus invariant: `sealMilestonePure` itself fails closed with `.unauthorized` for any non-owner. -/
theorem sealMilestonePure_rejects_nonOwner
    (store : MilestoneStore) (actor : Principal) (frontId : String)
    (commitId preModuleAddr : Address) (unresolvedConflicts : Nat)
    (checks : List MilestoneDeclCheck)
    (signCheckpoint : IxDE.IxNS.EpochCheckpointV1 → Except (RpcErrorCode × String) IxDE.IxNS.EpochCheckpointV1)
    (requireCleanSpecs : Bool) (extraWitness : ByteArray)
    (hwmVerify? : Option (IxDE.IxNS.PqSigVerifier × Option Address))
    (hnot : actor.isOwner = false) :
    ∃ msg, sealMilestonePure store actor frontId commitId preModuleAddr unresolvedConflicts
        checks signCheckpoint requireCleanSpecs extraWitness hwmVerify? =
      .error (.unauthorized, msg) := by
  obtain ⟨msg, hauth⟩ := sealMilestoneAuth_rejects_nonOwner actor frontId hnot
  refine ⟨msg, ?_⟩
  unfold sealMilestonePure
  simp [hauth, bind, Except.bind]

private theorem encAddr64_length (a : Address) :
    (IxDE.AgentM.Wire.encAddr64 a).length = 64 := by
  unfold IxDE.AgentM.Wire.encAddr64
  dsimp only
  split
  · rename_i h
    exact beq_iff_eq.mp h
  · simp

/-- Bonus invariant: `buildMilestoneHostReceipt` ALWAYS emits exact `330 B` (`≥ 194 B`)
    starting with canonical `F8 03` (`Ix.TagRegistry.ObjectTag.hostAdmissionReceipt`) bytes. -/
theorem buildMilestoneHostReceipt_header_and_size
    (claimDigest commitId preModuleAddr specAuditRoot : Address) (declCount : Nat) :
    let bs := buildMilestoneHostReceipt claimDigest commitId preModuleAddr specAuditRoot declCount
    bs.size = 330 ∧ bs.size ≥ 194 ∧ bs.data.toList.take 2 = [0xF8, 0x03] := by
  unfold buildMilestoneHostReceipt
  have h1 := encAddr64_length MILESTONE_SPEC_DIGEST
  have h2 := encAddr64_length claimDigest
  have h3 := encAddr64_length commitId
  have h4 := encAddr64_length preModuleAddr
  have h5 := encAddr64_length specAuditRoot
  have h6 : (IxDE.AgentM.Wire.encNatU64 declCount).length = 8 := rfl
  dsimp only
  have hsz :
      (ByteArray.mk ([0xF8, 0x03] ++
        IxDE.AgentM.Wire.encAddr64 MILESTONE_SPEC_DIGEST ++
        IxDE.AgentM.Wire.encAddr64 claimDigest ++
        IxDE.AgentM.Wire.encAddr64 commitId ++
        IxDE.AgentM.Wire.encAddr64 preModuleAddr ++
        IxDE.AgentM.Wire.encAddr64 specAuditRoot ++
        IxDE.AgentM.Wire.encNatU64 declCount).toArray).size = 330 := by
    simp only [ByteArray.size, List.size_toArray, List.length_append, List.length_cons,
      List.length_nil, h1, h2, h3, h4, h5, h6]
  refine ⟨hsz, by omega, rfl⟩

private theorem milestoneWhirHeaderPrefix_toList :
    milestoneWhirHeaderPrefix.data.toList =
      [0xF9, 0x04, 0x00, 0x06, 0x05, 0x01, 0x14, 0x00, 0x1C, 0x14, 0x01, 0x01, 0x00] := by
  decide

/-- Bonus invariant: every accepted `buildMilestoneWhirEnvelope` passes
    `IxDE.Wiki.Wire.isCertiWhirHeader` AND `IxDE.Git.shouldInlineObject .anchored .anchoredMilestoneProof`,
    so Class-Based 3B Git-Diet ALWAYS classifies it as an inlineable `< 500 KiB` milestone proof! -/
theorem buildMilestoneWhirEnvelope_gitDiet_inlines
    (claimDigest : Address) (witnessPayload : ByteArray)
    (hdr : WhirEnvelopeHeader) (envBytes : ByteArray)
    (hok : buildMilestoneWhirEnvelope claimDigest witnessPayload = .ok (hdr, envBytes)) :
    IxDE.Wiki.Wire.isCertiWhirHeader envBytes = true ∧
    IxDE.Git.shouldInlineObject .anchored .anchoredMilestoneProof envBytes = true := by
  have hbinds := buildMilestoneWhirEnvelope_binds_claim claimDigest witnessPayload hdr envBytes hok
  unfold buildMilestoneWhirEnvelope at hok
  dsimp only at hok
  rw [mkMilestoneWhirHeader_encode_eq] at hok
  dsimp only at hok
  split at hok
  · cases hok
  · cases hok
    have hcert : IxDE.Wiki.Wire.isCertiWhirHeader
        (((milestoneWhirHeaderPrefix ++
          (IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST).toBytes) ++
          (IxDE.TraceCert.addressToDigest64 claimDigest).toBytes) ++ witnessPayload) = true := by
      unfold IxDE.Wiki.Wire.isCertiWhirHeader
      simp only [ByteArray.data_append, Array.toList_append, milestoneWhirHeaderPrefix_toList,
        List.cons_append]
      decide
    refine ⟨hcert, ?_⟩
    unfold IxDE.Git.shouldInlineObject
    dsimp only
    have hle : ¬ (((milestoneWhirHeaderPrefix ++
          (IxDE.TraceCert.addressToDigest64 MILESTONE_SPEC_DIGEST).toBytes) ++
          (IxDE.TraceCert.addressToDigest64 claimDigest).toBytes) ++ witnessPayload).size >
        IxDE.Git.INLINE_MILESTONE_PROOF_MAX_BYTES := by
      have h500 : whirMaxEnvelopeBytes ≤ IxDE.Git.INLINE_MILESTONE_PROOF_MAX_BYTES := by decide
      have hsz := hbinds.2.2.2.2.2.2
      omega
    simp only [hle, ↓reduceIte, hcert]

end IxDE.Server.MilestoneSync
