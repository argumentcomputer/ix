import Std.Sync.Mutex
import Std.Sync.Semaphore
import IxDE.Elab
import IxDE.Store.Core
import IxDE.Server.Unix
import IxDE.Server.Safety
import IxDE.Server.Journal
import IxDE.Server.Proto
import IxDE.Server.Goals
import IxDE.Server.Fronts
import IxDE.Server.Approval
import IxDE.Server.SpecAudit
import IxDE.Server.DevBuild
import IxDE.Server.ResourceMail
import IxDE.Server.SelfHost
import IxDE.Server.MilestoneSync

/-!
# `IxDE.Server.Dispatcher` — Concurrent In-Process & `0o600` Unix-Socket `ixde-server` Engine

Ties together:
- `Std.Mutex`-protected `ServerState` (lanes, lane-subtree delegation tokens, retired `LANE_CLOSED`
  tokens, hierarchical proof-gated goals, typed cursor/dedup inbox).
- `WarmEnvCache` (`E9 1C` frozen `LoadedImportEnv` base cache) & `WarmProveSession` (multi-decl warm prefix).
- `PreIxonBridge` (`.lean` & `.ixp` → `VerifyElabV2` + `ElabClaimV2` + `verifyPairedElabV2`).
- `Safety.ensureConfinedPath` (strict symlink & reserved-root confinement on every file op).
- `Journal.runJournaledTransaction` & `Journal.recoverPendingJournals` (pre-mutation binary journals).
- Concurrent `0o600` `AF_UNIX` socket listener (`serveUnixSocket`) + `dup2(2,1)` FD isolation.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Dispatcher

open _root_.Ix
open _root_.Ix.Frontend.Elab.ImportBridge
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.WarmEnv
open IxDE.Elab.ProofOps
open IxDE.Server.Safety
open IxDE.Server.Journal
open IxDE.Server.Proto
open IxDE.Server.Goals
open IxDE.Server.Fronts
open IxDE.Server.Approval
open IxDE.Server.SpecAudit
open IxDE.Server.DevBuild
open IxDE.Server.ResourceMail
open IxDE.Server.SelfHost
open IxDE.Server.MilestoneSync
open IxDE.PreIxon
open IxDE.Store

/-! ## Section 1: Server State & Initialization -/

structure ServerInner where
  lanes               : Std.HashMap String LaneRecord := {}
  submittingLanes     : Std.HashSet String := {}
  tokens              : TokenStore
  goals               : GoalStore := GoalStore.empty
  inbox               : InboxStore := InboxStore.empty
  store               : IxStoreRepo := initRepo
  fronts              : FrontStore := FrontStore.empty
  approvals           : ApprovalQueue := ApprovalQueue.empty
  resPool             : ResourcePool := ResourcePool.empty
  convergence         : ConvergenceRegistry := ConvergenceRegistry.defaultCatalog
  milestones          : MilestoneStore := MilestoneStore.empty
  milestoneArtifacts  : Std.HashMap Nat (ByteArray × Option OpEntry) := {}
  milestoneCacheAddrs : Std.HashMap Nat Address := {}
  defaultEnv?         : Option FrozenImportBase := none

structure ServerHandle where
  repoRoot        : System.FilePath
  homeDir         : System.FilePath
  state           : Std.Mutex ServerInner
  warmCache       : WarmEnvCache
  proveSession    : WarmProveSession
  toolchain       : DevToolchainConfig
  startupRecovery : Array RecoveryAction := #[]

namespace ServerHandle

/-- Initialize an `ixde-server` bound to `repoRoot` with home directory `homeDir?` (default `<repo>/.ixde`).
    Immediately runs `Journal.recoverPendingJournals` on startup so incomplete pre-mutation journals
    are cleanly discarded and complete crashed journals are rolled back before serving requests! -/
def init (repoRoot : System.FilePath) (homeDir? : Option System.FilePath := none)
    (adminToken? : Option String := none)
    (ixccDevOverride? : Option System.FilePath := none)
    (frontendOverride? : Option System.FilePath := none)
    (ixBinOverride? : Option System.FilePath := none)
    (ixosdOverride? : Option System.FilePath := none)
    (ixosctlOverride? : Option System.FilePath := none)
    (cacheDirOverride? : Option System.FilePath := none) : IO (Except String ServerHandle) := do
  let realRepo ← try IO.FS.realPath repoRoot catch e =>
    return .error s!"ixde-server: invalid repoRoot '{repoRoot}': {e}"
  let homeDir := homeDir?.getD (realRepo / ".ixde")
  if let some parent := homeDir.parent then
    IO.FS.createDirAll parent
  Unix.ensurePrivateDir homeDir.toString
  Unix.ensurePrivateDir (homeDir / "store").toString
  Unix.ensurePrivateDir (homeDir / "store" / "decls").toString
  Unix.ensurePrivateDir (homeDir / "store" / "commits").toString
  Unix.ensurePrivateDir (homeDir / "store" / "oplog").toString
  let recovery ← match ← recoverPendingJournals homeDir realRepo with
    | .ok acts => pure acts
    | .error e => return .error e
  let adminTok ← match adminToken? with
    | some t =>
      unless validToken t do
        return .error "ixde-server: explicit adminToken must be a 64-char lowercase hex secret (256-bit)"
      pure t
    | none =>
      -- P0-1: Generate >=256-bit adminToken strictly from OS CSPRNG (`/dev/urandom`).
      generateCsprngToken
  let toolchain ← discoverToolchain realRepo homeDir
    ixccDevOverride? frontendOverride? ixBinOverride? ixosdOverride? ixosctlOverride? cacheDirOverride?
  let stMutex ← Std.Mutex.new {
    lanes := {}
    submittingLanes := {}
    tokens := { adminToken := adminTok }
    goals := GoalStore.empty
    inbox := InboxStore.empty
    store := initRepo
    fronts := FrontStore.empty
    approvals := ApprovalQueue.empty
    resPool := ResourcePool.empty
    convergence := ConvergenceRegistry.defaultCatalog
    milestones := MilestoneStore.empty
    milestoneArtifacts := {}
    milestoneCacheAddrs := {}
    defaultEnv? := none
  }
  let warmCache ← WarmEnvCache.new 64
  let proveSession ← WarmProveSession.new
  pure (.ok {
    repoRoot := realRepo
    homeDir
    state := stMutex
    warmCache
    proveSession
    toolchain
    startupRecovery := recovery
  })

/-- Install a warm `FrozenImportBase` as the server's default ambient import environment. -/
def setDefaultWarmBase (srv : ServerHandle) (base : FrozenImportBase) : IO Unit :=
  srv.state.atomically (modify fun st => { st with defaultEnv? := some base })

/-- Read the admin token for privileged owner operations. -/
def adminToken (srv : ServerHandle) : IO String :=
  srv.state.atomically do
    pure (← get).tokens.adminToken

/-! ## Section 2: Confined Logical Lane File I/O -/

/-- Read a file as seen by `laneId`: checks lane overlay first, else tombstones, else canonical repo
    (always strictly confined via `Safety.ensureConfinedPath`!). -/
def readLaneFile (srv : ServerHandle) (laneId relPath : String) :
    IO (Except (RpcErrorCode × String) String) := do
  match ← ensureConfinedPath srv.repoRoot relPath with
  | .error se => return .error (.pathConfinementViolation, toString se)
  | .ok absPath =>
    let overlay? ← srv.state.atomically do
      let st ← get
      match st.lanes[laneId]? with
      | none => pure (Except.error (.laneNotFound, s!"unknown lane '{laneId}'"))
      | some lrec =>
        if lrec.deleted.contains relPath then
          pure (Except.error (.goalError, s!"file '{relPath}' was deleted in lane '{laneId}'"))
        else
          pure (Except.ok lrec.files[relPath]?)
    match overlay? with
    | .error err => return .error err
    | .ok (some txt) => return .ok txt
    | .ok none =>
      if ← absPath.pathExists then
        let txt ← IO.FS.readFile absPath
        return .ok txt
      else
        return .error (.usageError, s!"file not found in lane '{laneId}' or repository: '{relPath}'")

/-- Read canonical repository file strictly WITHOUT any lane overlay (used for isolated baseline axioms!). -/
def readCanonicalFile? (srv : ServerHandle) (relPath : String) : IO (Option String) := do
  match ← ensureConfinedPath srv.repoRoot relPath with
  | .error _ => pure none
  | .ok absPath =>
    if ← absPath.pathExists then
      try some <$> IO.FS.readFile absPath catch _ => pure none
    else pure none

/-- Write a file into `laneId`'s overlay with optional CAS check on `expected?`,
    always enforcing `Safety.ensureConfinedPath` and active lane state! -/
def writeLaneFileCas (srv : ServerHandle) (laneId relPath contents : String)
    (expected? : Option String := none) : IO (Except (RpcErrorCode × String) CasWriteOutcome) := do
  match ← ensureConfinedPath srv.repoRoot relPath with
  | .error se => return .error (.pathConfinementViolation, toString se)
  | .ok absPath =>
    let repoBase? ←
      if ← absPath.pathExists then
        try some <$> IO.FS.readFile absPath catch _ => pure none
      else pure none
    srv.state.atomically do
      let st ← get
      if st.submittingLanes.contains laneId then
        return .error (.staleSource, s!"lane '{laneId}' is currently being submitted")
      let some lrec := st.lanes[laneId]?
        | return .error (.laneNotFound, s!"unknown lane '{laneId}'")
      unless lrec.state == .active do
        return .error (.laneClosed, s!"LANE_CLOSED: lane '{laneId}' is '{lrec.state.render}'")
      let current? : Option String :=
        if lrec.deleted.contains relPath then none
        else match lrec.files[relPath]? with
          | some s => some s
          | none => repoBase?
      if let some exp := expected? then
        if current? != some exp then
          return .ok (.stale (current?.getD ""))
      let baseFiles' :=
        if lrec.baseFiles.contains relPath then lrec.baseFiles
        else match repoBase? with
          | some b => lrec.baseFiles.insert relPath b
          | none => lrec.baseFiles
      let lrec' : LaneRecord := {
        lrec with
        version := lrec.version + 1
        files := lrec.files.insert relPath contents
        baseFiles := baseFiles'
        deleted := lrec.deleted.erase relPath
      }
      set { st with lanes := st.lanes.insert laneId lrec' }
      return .ok .written

private def moduleNameOfRelPath (relPath : String) : String :=
  let noExt := if relPath.endsWith ".lean" then (relPath.dropEnd 5).toString else relPath
  noExt.replace "/" "."

private def stripImportModifiers : List String → List String
  | "public" :: rest => stripImportModifiers rest
  | "meta" :: rest => stripImportModifiers rest
  | "private" :: rest => stripImportModifiers rest
  | xs => xs

private def sourceImportsModule (src targetMod targetShort : String) : Bool :=
  (src.splitOn "\n").any fun ln =>
    let toks := (ln.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    match stripImportModifiers toks with
    | "import" :: "all" :: modTok :: _ => modTok == targetMod || modTok == targetShort
    | "import" :: modTok :: _ => modTok == targetMod || modTok == targetShort
    | _ => false

/-- Discover real dependent `.lean` module sources in `laneId` (overlay + confined canonical repo)
    that `import` `targetRelPath` (`P1-7`: replaces hardcoded `#[]` in `verify` and `goalAccept`). -/
def collectAffectedModuleSources (srv : ServerHandle) (laneId targetRelPath : String) :
    IO (Array (String × String)) := do
  let targetMod := moduleNameOfRelPath targetRelPath
  let targetShort := (targetMod.splitOn ".").getLastD targetMod
  let (overlayFiles, deletedSet) ← srv.state.atomically do
    match (← get).lanes[laneId]? with
    | some lrec => pure (lrec.files, lrec.deleted)
    | none => pure (({} : Std.HashMap String String), ({} : Std.HashSet String))
  let mut candidates : Std.HashMap String String := {}
  -- 1. Include lane-overlay `.lean` files
  for (rel, txt) in overlayFiles.toList do
    if rel != targetRelPath && rel.endsWith ".lean" && !deletedSet.contains rel then
      candidates := candidates.insert rel txt
  -- 2. Walk confined top-level & nested `.lean` files under `repoRoot` (bounded depth = 8)
  let rec scanDir : Nat → System.FilePath → String → Std.HashMap String String → IO (Std.HashMap String String)
    | 0, _, _, acc => pure acc
    | fuel + 1, dir, relPrefix, acc => do
      let entries ← try dir.readDir catch _ => pure #[]
      let mut m := acc
      for entry in entries do
        let name := entry.fileName
        if reservedDirNames.contains name then continue
        let rel := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"
        let isLink ← Unix.isSymlink entry.path.toString
        if isLink then continue
        if ← entry.path.isDir then
          m ← scanDir fuel entry.path rel m
        else if rel != targetRelPath && rel.endsWith ".lean" && !deletedSet.contains rel && !m.contains rel then
          match ← ensureConfinedPath srv.repoRoot rel with
          | .ok absP =>
            let txt? ← try some <$> IO.FS.readFile absP catch _ => pure none
            if let some txt := txt? then
              m := m.insert rel txt
          | .error _ => pure ()
      pure m
  candidates ← scanDir 8 srv.repoRoot "" candidates
  let mut affected : Array (String × String) := #[]
  for (rel, txt) in candidates.toList do
    if sourceImportsModule txt targetMod targetShort then
      affected := affected.push (moduleNameOfRelPath rel, txt)
  pure affected

/-! ## Section 3: Main RPC Request Dispatcher -/

private def splitLaneTarget (target : String) : Option (String × String) :=
  match target.splitOn ":" with
  | [lid, rel] => if lid.isEmpty || rel.isEmpty then none else some (lid, rel)
  | _ => none

private def targetLaneForDevTarget (targetKind target : String) : Option String :=
  if targetKind == "workspace" then
    some target
  else
    match splitLaneTarget target with
    | some (lid, _) => some lid
    | none => none

private def targetLaneOfOp : RpcOp → Option String
  | .status lid => some lid
  | .forkLane p _ => some p
  | .finishLane lid => some lid
  | .discardLane lid => some lid
  | .delegate lid _ _ => some lid
  | .revoke lid => some lid
  | .readFile lid _ => some lid
  | .writeFile lid _ _ _ => some lid
  | .declarations lid _ => some lid
  | .showDecl lid _ _ => some lid
  | .contextDecl lid _ _ => some lid
  | .goals lid _ _ => some lid
  | .prove lid _ _ _ _ => some lid
  | .proveSessionStep lid _ => some lid
  | .extractSorry lid _ _ _ _ => some lid
  | .extractGoal lid _ _ _ _ => some lid
  | .extractHave lid _ _ _ _ _ => some lid
  | .nearestSorries lid _ _ => some lid
  | .verify lid _ _ _ _ _ _ _ => some lid
  | .goalAccept _ lid => some lid
  | .submitLane lid => some lid
  | .frontAgentRegister fid _ _ _ => some fid
  | .frontAgentUpdate fid ag _ _ => some (agentLaneId fid ag)
  | .frontMergeAgent fid _ => some fid
  | .storePutDecl ws _ _ => some ws
  | .storeUndo ws => some ws
  | .storeResolveConflict ws _ => some ws
  | .devCompile tk tgt _ _ _ => targetLaneForDevTarget tk tgt
  | .devTest tk tgt _ _ _ _ _ => targetLaneForDevTarget tk tgt
  | .dogfoodImport lid _ _ => some lid
  | _ => none

private def isStatusOnlyOp : RpcOp → Bool
  | .status _ => true
  | .ping => true
  | .help _ _ => true
  | .frontList => true
  | .frontStatus _ => true
  | .frontApprovals _ _ => true
  | .specAudit _ _ => true
  | .frontDashboard => true
  | .capStatus => true
  | .capMailRead _ _ => true
  | .sipStatus => true
  | .milestoneStatus _ => true
  | .milestoneVerify _ _ => true
  | _ => false

private def ancestorDir (p : System.FilePath) : Nat → Option System.FilePath
  | 0 => some p
  | n + 1 => p.parent.bind fun par => ancestorDir par n

/-- Discover the ambient Ix/IxOS repository root from configured toolchain binary paths
    when `ixde-server` is started against an isolated workspace `--repo`. -/
private def toolchainRepoRoot? (tc : DevToolchainConfig) : IO (Option System.FilePath) := do
  let cands5 : List (Option System.FilePath) :=
    [tc.ixosdPath?, tc.ixccDevPath?, tc.frontendPath?, tc.ixosctlPath?]
  for c? in cands5 do
    if let some p := c? then
      if let some anc := ancestorDir p 5 then
        if ← (anc / "IxOS").pathExists then
          return some anc
  if let some ixP := tc.ixBinPath? then
    if let some anc := ancestorDir ixP 4 then
      if ← (anc / "IxOS").pathExists then
        return some anc
  return none

private def resolveServiceRepoRoot (srv : ServerHandle) (svc : ServiceConvergenceRecord) :
    IO System.FilePath := do
  if svc.sourceKind == "native-bin" then
    if validateRepoArtifactRelPath svc.sourceTarget then
      if ← (srv.repoRoot / svc.sourceTarget).pathExists then
        return srv.repoRoot
      if let some tcRoot ← toolchainRepoRoot? srv.toolchain then
        return tcRoot
    return srv.repoRoot
  else if svc.sourceKind == "ixos-demo" then
    if (validateRepoRelPath svc.sourceTarget).isOk then
      if ← (srv.repoRoot / svc.sourceTarget).pathExists then
        return srv.repoRoot
      if let some tcRoot ← toolchainRepoRoot? srv.toolchain then
        return tcRoot
    return srv.repoRoot
  else
    return srv.repoRoot

private def validateOptionalGitDir (gitDir? : Option String) :
    Except (RpcErrorCode × String) Unit :=
  match gitDir? with
  | none => .ok ()
  | some g =>
    if g.trimAscii.isEmpty || g.toList.any isControlOrNulChar then
      .error (.usageError, "invalid gitDir path (empty or contains control/NUL characters)")
    else
      .ok ()

private def resolveMilestoneSyncPaths (homeDir : System.FilePath)
    (gitDir? : Option String) (fallbackGitPath? : Option String := none) :
    System.FilePath × System.FilePath :=
  match gitDir?.orElse (fun _ => fallbackGitPath?) with
  | none =>
    (homeDir / "git-sync" / "repo.git", homeDir / "git-sync" / "v10")
  | some g =>
    let gp := System.FilePath.mk g
    let v10 := match gp.parent with
      | some par => par / "v10"
      | none => homeDir / "git-sync" / "v10"
    (gp, v10)

private def findExistingIxobj? : Nat → System.FilePath → IO (Option ByteArray)
  | 0, _ => pure none
  | fuel + 1, dir => do
    let entries ← try dir.readDir catch _ => pure #[]
    for entry in entries do
      let isLink ← Unix.isSymlink entry.path.toString
      if isLink then continue
      if ← entry.path.isDir then
        if let some found ← findExistingIxobj? fuel entry.path then
          return some found
      else if entry.fileName.endsWith ".ixobj" then
        let bs? ← try
            let raw ← Unix.readFileStrict entry.path.toString 0xFFFFFFFFFFFFFFFF (4 * 1024 * 1024)
            pure (if raw.size > 0 then some raw else none)
          catch _ => pure none
        if let some bs := bs? then
          return some bs
    pure none

private def findOrSynthBuildCacheSample (cacheDir : System.FilePath) (ms : MilestoneRecord) :
    IO ByteArray := do
  if let some realObj ← findExistingIxobj? 2 cacheDir then
    return realObj
  let chunk :=
    s!"IXDE-IXCC-DEV-CACHE-V0.7:{ms.frontId}:ms={ms.milestoneId}:ep={ms.epochSeq}:claim={hexOfBytes ms.claimDigest.hash}:"
  return (chunk ++ chunk).toUTF8

/-- Reclaim any live hardware resource leases (and active `BenchCap`) held by or in-flight to
    principals bound to `laneId` or its descendant subtree so finished, discarded, submitted,
    or revoked agents never strand hardware. -/
private def reclaimLaneResources (st : ServerInner) (lanes : Std.HashMap String LaneRecord)
    (laneId : String) : ResourcePool := Id.run do
  let mut addrs : List String := []
  for (_, tok) in st.tokens.activeTokens.toList do
    if isInLaneSubtree lanes laneId tok.boundLane then
      let addr := s!"{tok.participant}/{tok.agent}"
      if !addrs.contains addr then addrs := addr :: addrs
  for (_, tok) in st.tokens.retiredTokens.toList do
    if isInLaneSubtree lanes laneId tok.boundLane then
      let addr := s!"{tok.participant}/{tok.agent}"
      if !addrs.contains addr then addrs := addr :: addrs
  for fr in st.fronts.listAll do
    for ag in fr.agents do
      if isInLaneSubtree lanes laneId ag.laneId then
        let addr := s!"{ag.participant}/{ag.agentName}"
        if !addrs.contains addr then addrs := addr :: addrs
  let mut rp := st.resPool
  for addr in addrs do
    let (rp', _) := reclaimAgentOnCrash rp addr
    rp := rp'
  rp

private def gpuScrubFields (rp : ResourcePool) : ResourceKey → List RpcField
  | .gpu gid =>
    match findGpu? rp gid with
    | some g => [
        { key := "vram_epoch", val := toString g.vramEpoch },
        { key := "scrub_count", val := toString g.scrubCount },
        { key := "quiesced", val := toString g.quiesced }
      ]
    | none => []
  | _ => []

private def storeErrorMsg : StoreError → String
  | .invalidArg m => m
  | .notFound m => m
  | .accessDenied m => m
  | .alreadyExists m => m
  | .unresolvedConflict nm => s!"unresolved conflict on '{nm}'"

/-- Durably persist canonical `E9 1D` PreDecl, `E9 0A` Commit, and `E9 0B` OpEntry files
    under `<homeDir>/store/` (ZERO JSON). -/
private def persistStoreObjects (homeDir : System.FilePath)
    (decl? : Option (Address × PreDecl) := none)
    (commit? : Option Commit := none)
    (opEntry? : Option OpEntry := none) : IO Unit := do
  if let some (dh, d) := decl? then
    let p := homeDir / "store" / "decls" / s!"{hexOfBytes dh.hash}.ixp"
    if !(← p.pathExists) then
      atomicWriteBytesDurable p (encodePreDeclEnvelope d)
  if let some c := commit? then
    match encodeCommitRecord c with
    | .ok bytes =>
      let p := homeDir / "store" / "commits" / s!"{hexOfBytes c.commitId.hash}.ixc"
      if !(← p.pathExists) then
        atomicWriteBytesDurable p bytes
    | .error _ => pure ()
  if let some op := opEntry? then
    match encodeOpEntry op with
    | .ok bytes =>
      let p := homeDir / "store" / "oplog" / s!"op-{op.seq}.ixo"
      if !(← p.pathExists) then
        atomicWriteBytesDurable p bytes
    | .error _ => pure ()

private def parseSinglePreDecl (sExpr : String) : Except String PreDecl := do
  let m ← parsePreModule sExpr
  match m.decls with
  | [d] => pure d
  | [] => throw "PreIxon S-expr contained zero declarations"
  | _ => throw "expected a single PreDecl S-expr"

/-- Dispatch one typed `RpcRequest` against `srv` (thread-safe across concurrent callers).
    - `trustedInProcessOwner` MUST remain `false` for all decoded Unix-socket wire frames (`P0-1`);
      `authToken? = none` fails closed with `.unauthorized` unless explicitly called in-process with
      `trustedInProcessOwner := true`. -/
def dispatch (srv : ServerHandle) (req : RpcRequest)
    (cancel? : Option CancelToken := none)
    (trustedInProcessOwner : Bool := false) : IO RpcResponse := do
  let reqId := req.requestId
  let targetLane? := targetLaneOfOp req.op
  let statusOp := isStatusOnlyOp req.op

  -- Authenticate & enforce lane-subtree + retired-token (`LANE_CLOSED`) authority!
  let authRes ← srv.state.atomically do
    let st ← get
    pure (authorizeToken st.tokens st.lanes req.authToken? targetLane? statusOp trustedInProcessOwner)
  let actor ← match authRes with
    | .ok p => pure p
    | .error (code, msg) => return RpcResponse.failure reqId code msg

  let loaded? ← srv.state.atomically do
    pure ((← get).defaultEnv?.map (·.loaded))

  match req.op with
  | .ping =>
    return RpcResponse.success reqId { summary := "pong", fields := [{ key := "protocol", val := "IxON-v6-EA13" }] }

  | .help workerMode cmd? =>
    match cmd? with
    | none =>
      return RpcResponse.success reqId { summary := Help.renderGlobal workerMode }
    | some cmdName =>
      match Help.renderCommand cmdName workerMode with
      | some txt => return RpcResponse.success reqId { summary := txt }
      | none => return RpcResponse.failure reqId .usageError s!"unknown or unauthorized help command '{cmdName}'"

  | .warmEnvStats =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may inspect global warmEnvStats"
    let st ← srv.warmCache.stats
    return RpcResponse.success reqId {
      summary := s!"entries={st.entries} hits={st.hits} misses={st.misses} evictions={st.evictions}"
      fields := [
        { key := "entries", val := toString st.entries },
        { key := "hits", val := toString st.hits },
        { key := "misses", val := toString st.misses },
        { key := "evictions", val := toString st.evictions }
      ]
    }

  | .status laneId =>
    let res ← srv.state.atomically do
      let st ← get
      match st.lanes[laneId]? with
      | none => pure (RpcResponse.failure reqId .laneNotFound s!"unknown lane '{laneId}'")
      | some lrec =>
        pure (RpcResponse.success reqId {
          summary := lrec.state.render
          fields := [
            { key := "lane", val := lrec.laneId },
            { key := "state", val := lrec.state.render },
            { key := "parent", val := lrec.parentLane?.getD "" },
            { key := "changed_files", val := toString lrec.files.size }
          ]
        })
    return res

  | .newLane laneId =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may create top-level lanes"
    unless validLaneId laneId do
      return RpcResponse.failure reqId .invalidLaneId s!"invalid lane ID '{laneId}'"
    srv.state.atomically do
      let st ← get
      if st.lanes.contains laneId then
        return RpcResponse.failure reqId .usageError s!"lane '{laneId}' already exists"
      let lrec : LaneRecord := { laneId, parentLane? := none, state := .active }
      set { st with lanes := st.lanes.insert laneId lrec }
      return RpcResponse.success reqId {
        summary := s!"created lane '{laneId}'"
        fields := [{ key := "lane", val := laneId }, { key := "state", val := "active" }]
      } (persisted := true)

  | .forkLane parentId childId =>
    unless validLaneId parentId && validLaneId childId do
      return RpcResponse.failure reqId .invalidLaneId "invalid parent or child lane ID"
    srv.state.atomically do
      let st ← get
      if st.submittingLanes.contains parentId then
        return RpcResponse.failure reqId .staleSource s!"parent lane '{parentId}' is currently being submitted"
      let some parent := st.lanes[parentId]?
        | return RpcResponse.failure reqId .laneNotFound s!"unknown parent lane '{parentId}'"
      unless parent.state == .active do
        return RpcResponse.failure reqId .laneClosed s!"LANE_CLOSED: parent lane '{parentId}' is '{parent.state.render}'"
      if st.lanes.contains childId then
        return RpcResponse.failure reqId .usageError s!"lane '{childId}' already exists"
      let child : LaneRecord := {
        laneId := childId
        parentLane? := some parentId
        state := .active
        files := parent.files
        baseFiles := parent.baseFiles
        deleted := parent.deleted
      }
      set { st with lanes := st.lanes.insert childId child }
      return RpcResponse.success reqId {
        summary := s!"forked lane '{childId}' from '{parentId}'"
        fields := [{ key := "lane", val := childId }, { key := "parent", val := parentId }]
      } (persisted := true)

  | .finishLane laneId =>
    srv.state.atomically do
      let st ← get
      if st.submittingLanes.contains laneId then
        return RpcResponse.failure reqId .staleSource s!"lane '{laneId}' is currently being submitted"
      let some lrec := st.lanes[laneId]?
        | return RpcResponse.failure reqId .laneNotFound s!"unknown lane '{laneId}'"
      if lrec.state == .submitted || lrec.state == .discarded then
        return RpcResponse.failure reqId .laneClosed s!"LANE_CLOSED: lane '{laneId}' is already '{lrec.state.render}'"
      let lrec' := { lrec with state := .finished, version := lrec.version + 1 }
      let lanes' := st.lanes.insert laneId lrec'
      let tokens' := st.tokens.retireLaneTokens lanes' laneId "finished"
      let resPool' := reclaimLaneResources st lanes' laneId
      set { st with lanes := lanes', tokens := tokens', resPool := resPool' }
      return RpcResponse.success reqId {
        summary := s!"finished lane '{laneId}'"
        fields := [{ key := "lane", val := laneId }, { key := "state", val := "finished" }]
      } (persisted := true)

  | .discardLane laneId =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may discard lanes"
    srv.state.atomically do
      let st ← get
      if st.submittingLanes.contains laneId then
        return RpcResponse.failure reqId .staleSource s!"lane '{laneId}' is currently being submitted"
      let some lrec := st.lanes[laneId]?
        | return RpcResponse.failure reqId .laneNotFound s!"unknown lane '{laneId}'"
      if lrec.state == .submitted || lrec.state == .discarded then
        return RpcResponse.failure reqId .laneClosed s!"LANE_CLOSED: lane '{laneId}' is already '{lrec.state.render}'"
      let lrec' := { lrec with state := .discarded, version := lrec.version + 1 }
      let lanes' := st.lanes.insert laneId lrec'
      let tokens' := st.tokens.retireLaneTokens lanes' laneId "discarded"
      let resPool' := reclaimLaneResources st lanes' laneId
      set { st with lanes := lanes', tokens := tokens', resPool := resPool' }
      return RpcResponse.success reqId {
        summary := s!"discarded lane '{laneId}'"
        fields := [{ key := "lane", val := laneId }, { key := "state", val := "discarded" }]
      } (persisted := true)

  | .listLanes =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may enumerate all lanes"
    srv.state.atomically do
      let st ← get
      let items := st.lanes.toList.map fun (id, r) => s!"{id}:{r.state.render}"
      return RpcResponse.success reqId { summary := s!"{items.length} lane(s)", items }

  | .delegate laneId participant agent =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may mint delegated lane tokens"
    unless validPrincipalName participant && validPrincipalName agent do
      return RpcResponse.failure reqId .usageError "invalid participant or agent name"
    -- P0-1: Generate >=256-bit random session token strictly from OS CSPRNG (`/dev/urandom`).
    let secretTok ← generateCsprngToken
    srv.state.atomically do
      let st ← get
      let some lrec := st.lanes[laneId]?
        | return RpcResponse.failure reqId .laneNotFound s!"unknown lane '{laneId}'"
      unless lrec.state == .active do
        return RpcResponse.failure reqId .laneClosed s!"LANE_CLOSED: cannot delegate closed lane '{laneId}'"
      match st.tokens.mintTokenWithSecret secretTok laneId participant agent with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (tokens', tok) =>
        set { st with tokens := tokens' }
        return RpcResponse.success reqId {
          summary := s!"delegated lane '{laneId}' to {participant}/{agent}"
          fields := [
            { key := "token", val := tok.token },
            { key := "lane", val := laneId },
            { key := "principal", val := s!"{participant}/{agent}" }
          ]
        } (persisted := true)

  | .revoke laneId =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may revoke lane tokens"
    srv.state.atomically do
      let st ← get
      unless st.lanes.contains laneId do
        return RpcResponse.failure reqId .laneNotFound s!"unknown lane '{laneId}'"
      let tokens' := st.tokens.retireLaneTokens st.lanes laneId "revoked"
      let resPool' := reclaimLaneResources st st.lanes laneId
      set { st with tokens := tokens', resPool := resPool' }
      return RpcResponse.success reqId { summary := s!"revoked tokens for lane '{laneId}'" } (persisted := true)

  | .readFile laneId relPath =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok txt =>
      return RpcResponse.success reqId {
        summary := txt
        fields := [{ key := "path", val := relPath }, { key := "bytes", val := toString txt.toUTF8.size }]
      }

  | .writeFile laneId relPath contents expected? =>
    match ← srv.writeLaneFileCas laneId relPath contents expected? with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok .written =>
      return RpcResponse.success reqId {
        summary := s!"wrote '{relPath}' in lane '{laneId}'"
        fields := [{ key := "path", val := relPath }]
      } (persisted := true)
    | .ok (.stale _) =>
      return RpcResponse.failure reqId .staleSource s!"file '{relPath}' changed concurrently"

  | .elabSource modName src emitTier1 =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may invoke unscoped elabSource"
    match ← CancelToken.check cancel? "rpc-elabSource" with
    | .error msg => return RpcResponse.failure reqId .cancelled msg
    | .ok () => pure ()
    match elaborateAndCertifyV2 (.leanSource src modName) loaded? none none emitTier1 true with
    | .error e => return RpcResponse.failure reqId .elabFailed e
    | .ok art =>
      return RpcResponse.success reqId {
        summary := s!"elaborated {art.liteV6.consts.size} constant(s)"
        fields := [
          { key := "module", val := art.moduleName },
          { key := "claim_digest", val := toString art.claimDigest },
          { key := "output_addr", val := toString art.outputAddr },
          { key := "tier1_theorems", val := toString art.certifiedTheorems.size }
        ]
        digest? := some art.claimDigest
        rawBytes? := some art.claimBytes
      }

  | .elabPreIxon modName wire emitTier1 =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may invoke unscoped elabPreIxon"
    match ← CancelToken.check cancel? "rpc-elabPreIxon" with
    | .error msg => return RpcResponse.failure reqId .cancelled msg
    | .ok () => pure ()
    match elaborateAndCertifyV2 (.preIxonBytes wire modName []) loaded? none none emitTier1 true with
    | .error e => return RpcResponse.failure reqId .elabFailed e
    | .ok art =>
      return RpcResponse.success reqId {
        summary := s!"elaborated PreIxon ({art.liteV6.consts.size} constant(s))"
        fields := [
          { key := "module", val := art.moduleName },
          { key := "claim_digest", val := toString art.claimDigest },
          { key := "output_addr", val := toString art.outputAddr }
        ]
        digest? := some art.claimDigest
        rawBytes? := some art.claimBytes
      }

  | .declarations laneId relPath =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match listDeclarations src loaded? with
      | .error e => return RpcResponse.failure reqId .elabFailed e
      | .ok ds =>
        let items := ds.toList.map fun d => s!"{d.kind} {d.name} (line {d.line})"
        return RpcResponse.success reqId { summary := s!"{ds.size} declaration(s)", items }

  | .showDecl laneId relPath query =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match showDeclaration src query loaded? with
      | .error e =>
        let code := if e.startsWith "DECLARATION_AMBIGUOUS" then .declarationAmbiguous
                    else .declarationNotFound
        return RpcResponse.failure reqId code e
      | .ok (d, slice) =>
        return RpcResponse.success reqId {
          summary := slice
          fields := [{ key := "declaration", val := d.name }, { key := "line", val := toString d.line }]
        }

  | .contextDecl laneId relPath query =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match inspectContext src query loaded? with
      | .error e =>
        let code := if e.startsWith "DECLARATION_AMBIGUOUS" then .declarationAmbiguous
                    else if e.startsWith "DECLARATION_NOT_FOUND" then .declarationNotFound
                    else .elabFailed
        return RpcResponse.failure reqId code e
      | .ok ctx =>
        return RpcResponse.success reqId {
          summary := s!"{ctx.name} : {ctx.fullType}"
          fields := [
            { key := "declaration", val := ctx.name },
            { key := "kind", val := ctx.kind },
            { key := "type", val := ctx.fullType }
          ]
          items := ctx.axioms
          digest? := ctx.constAddr?
        }

  | .goals laneId relPath query =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match inspectGoals src query loaded? with
      | .error e => return RpcResponse.failure reqId .elabFailed e
      | .ok gs =>
        let items := gs.toList.map fun g => s!"{g.mvarId} : {g.target} (closed: {g.closedType})"
        return RpcResponse.success reqId { summary := s!"{gs.size} open goal(s)", items }

  | .prove laneId relPath query proofBody checkOnly =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok initSrc =>
      let casWriter : String → String → IO CasWriteOutcome := fun expSrc newSrc => do
        match ← srv.writeLaneFileCas laneId relPath newSrc (some expSrc) with
        | .ok out => pure out
        | .error _ => pure (.stale "")
      let res ← srv.proveSession.proveWithCasRebase relPath initSrc query proofBody
        checkOnly casWriter loaded? true true cancel?
      if res.ok then
        return RpcResponse.success reqId {
          summary := s!"proved {res.declaration} (cas_retries={res.casRetriesUsed})"
          fields := [
            { key := "declaration", val := res.declaration },
            { key := "prefix_cache_hit", val := toString res.prefixCacheHit },
            { key := "cas_retries", val := toString res.casRetriesUsed }
          ]
          digest? := res.elabClaimDigest?
        } (persisted := res.persisted)
      else
        let code := match res.errorCode? with
          | some "STALE_SOURCE" => .staleSource
          | some "DECLARATION_NOT_FOUND" => .declarationNotFound
          | some "DECLARATION_AMBIGUOUS" => .declarationAmbiguous
          | some "CANCELLED" => .cancelled
          | _ => .elabFailed
        return RpcResponse.failure reqId code (if res.declDiagnostics.isEmpty then res.otherDiagnostics else res.declDiagnostics)

  | .proveSessionStep laneId reqBytes =>
    let stepReq ← match ProveSessionReq.decode reqBytes with
      | .ok r => pure r
      | .error e => return RpcResponse.failure reqId .usageError e
    match ← srv.readLaneFile laneId stepReq.filePath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      let res ← srv.proveSession.tryCandidate stepReq.filePath src stepReq.declaration
        stepReq.proofBody loaded? true stepReq.emitClaim cancel?
      let respObj : ProveSessionResp := { sessionSeq := stepReq.sessionSeq, result := res }
      let respWire := respObj.encode
      if res.ok then
        return RpcResponse.success reqId {
          summary := s!"session#{stepReq.sessionSeq} proved {res.declaration} (prefix_hit={res.prefixCacheHit})"
          fields := [
            { key := "declaration", val := res.declaration },
            { key := "prefix_cache_hit", val := toString res.prefixCacheHit }
          ]
          digest? := res.elabClaimDigest?
          rawBytes? := some respWire
        }
      else
        return RpcResponse.failure reqId .elabFailed res.declDiagnostics { rawBytes? := some respWire }

  | .extractSorry laneId relPath query helperName checkOnly =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match extractSorry src query helperName loaded? with
      | .error e => return RpcResponse.failure reqId .elabFailed e
      | .ok ext =>
        let mut persisted := false
        if !checkOnly then
          match ← srv.writeLaneFileCas laneId relPath ext.updatedSource (some src) with
          | .ok .written => persisted := true
          | .ok (.stale _) => return RpcResponse.failure reqId .staleSource "file changed during extract-sorry"
          | .error (c, m) => return RpcResponse.failure reqId c m
        return RpcResponse.success reqId {
          summary := ext.helperSource
          fields := [{ key := "helper", val := ext.helperName }, { key := "enclosing", val := ext.enclosingDecl }]
        } (persisted := persisted)

  | .extractGoal laneId relPath query helperName checkOnly =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match extractGoal src query helperName loaded? with
      | .error e => return RpcResponse.failure reqId .elabFailed e
      | .ok ext =>
        let mut persisted := false
        if !checkOnly then
          match ← srv.writeLaneFileCas laneId relPath ext.updatedSource (some src) with
          | .ok .written => persisted := true
          | .ok (.stale _) => return RpcResponse.failure reqId .staleSource "file changed during extract-goal"
          | .error (c, m) => return RpcResponse.failure reqId c m
        return RpcResponse.success reqId {
          summary := ext.helperSource
          fields := [{ key := "helper", val := ext.helperName }, { key := "enclosing", val := ext.enclosingDecl }]
        } (persisted := persisted)

  | .extractHave laneId relPath query haveName helperName checkOnly =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      match extractHave src query haveName helperName loaded? with
      | .error e => return RpcResponse.failure reqId .elabFailed e
      | .ok ext =>
        let mut persisted := false
        if !checkOnly then
          match ← srv.writeLaneFileCas laneId relPath ext.updatedSource (some src) with
          | .ok .written => persisted := true
          | .ok (.stale _) => return RpcResponse.failure reqId .staleSource "file changed during extract-have"
          | .error (c, m) => return RpcResponse.failure reqId c m
        return RpcResponse.success reqId {
          summary := ext.helperSource
          fields := [{ key := "helper", val := ext.helperName }, { key := "enclosing", val := ext.enclosingDecl }]
        } (persisted := persisted)

  | .nearestSorries laneId relPath query =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok src =>
      let rep := verifyDecl src query { noSorry := false } loaded? none none #[]
      let items := rep.sorryDependencies.toList.map fun s =>
        match s.constAddr? with
        | some a => s!"{s.declName} #{a}"
        | none => s.declName
      return RpcResponse.success reqId {
        summary := s!"sorry_status={rep.sorryStatus.render}"
        fields := [{ key := "sorry_status", val := rep.sorryStatus.render }]
        items
      }

  | .verify laneId relPath query noSorry noNewAxioms noUnsafe affected expectedType? =>
    match ← srv.readLaneFile laneId relPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok laneSrc =>
      let baseSrc? ← srv.readCanonicalFile? relPath
      let affSources ← if affected then srv.collectAffectedModuleSources laneId relPath else pure #[]
      if affected && affSources.isEmpty then
        return RpcResponse.failure reqId .policyFailed
          s!"verify --affected failed closed for '{relPath}': no dependent affected modules discovered"
          { items := #["affected_missing"].toList }
      let opts : VerifyOptions := {
        noSorry, noNewAxioms, noUnsafe, expectedType?, affected,
        emitElabClaimV2 := true, seedPrelude := true
      }
      -- Note: baseline runs WITHOUT lane overlay imports (`canonicalBaselineLoaded? := none`)!
      let rep := verifyDecl laneSrc query opts loaded? baseSrc? none affSources
      if rep.ok then
        return RpcResponse.success reqId {
          summary := s!"verified {rep.declaration}"
          fields := [
            { key := "declaration", val := rep.declaration },
            { key := "sorry_status", val := rep.sorryStatus.render },
            { key := "type", val := rep.typePretty }
          ]
          items := rep.axioms.toList
          digest? := rep.elabClaimDigest?
        }
      else
        return RpcResponse.failure reqId .policyFailed
          (s!"verify failed for '{rep.declaration}': " ++ ", ".intercalate rep.policyFailures.toList)
          { items := rep.policyFailures.toList }

  | .goalCreate desc parentId? file? decl? expectedType? assignee? noSorry =>
    let spec? : Option GoalSpec := match file?, decl? with
      | some f, some d => some { file := f, declaration := d, expectedType?, noSorry }
      | _, _ => none
    srv.state.atomically do
      let st ← get
      match st.goals.createGoal actor desc parentId? spec? assignee? with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (gs', g) =>
        set { st with goals := gs' }
        return RpcResponse.success reqId {
          summary := s!"created goal {g.id}"
          fields := [
            { key := "id", val := g.id },
            { key := "rev", val := toString g.rev },
            { key := "status", val := g.status.render }
          ]
        } (persisted := true)

  | .goalSplit parentId childDescs =>
    let specs := childDescs.map fun d => (d, (none : Option GoalSpec), (none : Option String))
    srv.state.atomically do
      let st ← get
      match st.goals.splitGoal actor parentId specs with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (gs', children) =>
        set { st with goals := gs' }
        return RpcResponse.success reqId {
          summary := s!"split {parentId} into {children.length} child goal(s)"
          items := children.map (·.id)
        } (persisted := true)

  | .goalRevise goalId expectedRev desc? asg? laneId? =>
    srv.state.atomically do
      let st ← get
      match st.goals.reviseGoal actor goalId expectedRev desc? none asg? laneId? none with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (gs', g) =>
        set { st with goals := gs' }
        return RpcResponse.success reqId {
          summary := s!"revised goal {g.id} -> rev {g.rev}"
          fields := [{ key := "id", val := g.id }, { key := "rev", val := toString g.rev }]
        } (persisted := true)

  | .goalAccept goalId laneId =>
    let goal? ← srv.state.atomically do pure ((← get).goals.find? goalId)
    let some g := goal?
      | return RpcResponse.failure reqId .goalError s!"unknown goal '{goalId}'"
    let some sp := g.spec?
      | return RpcResponse.failure reqId .goalError s!"goal '{goalId}' has no formal GoalSpec"
    match ← srv.readLaneFile laneId sp.file with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok laneSrc =>
      let baseSrc? ← srv.readCanonicalFile? sp.file
      let affSources ← srv.collectAffectedModuleSources laneId sp.file
      srv.state.atomically do
        let st ← get
        match st.goals.acceptGoal actor goalId laneId laneSrc loaded? baseSrc? none affSources with
        | .error (c, m) => return RpcResponse.failure reqId c m
        | .ok (gs', g', rep) =>
          set { st with goals := gs' }
          return RpcResponse.success reqId {
            summary := s!"accepted goal {g'.id} (verified {sp.declaration})"
            fields := [
              { key := "id", val := g'.id },
              { key := "status", val := g'.status.render },
              { key := "declaration", val := rep.declaration }
            ]
            digest? := g'.acceptedClaimDigest?
          } (persisted := true)

  | .goalList =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may list all goals"
    srv.state.atomically do
      let st ← get
      let items := st.goals.listAll.map fun g => s!"{g.id}[rev={g.rev},{g.status.render}]: {g.description}"
      return RpcResponse.success reqId { summary := s!"{items.length} goal(s)", items }

  | .inboxSend recipient kind body goalId? laneId? dedupKey? =>
    srv.state.atomically do
      let st ← get
      let (ib', msg, deduped) := st.inbox.sendMessage actor.address recipient
        (MessageKind.ofString kind) body goalId? laneId? dedupKey?
      set { st with inbox := ib' }
      return RpcResponse.success reqId {
        summary := if deduped then s!"dedup seq={msg.seq}" else s!"sent seq={msg.seq}"
        fields := [
          { key := "seq", val := toString msg.seq },
          { key := "deduplicated", val := toString deduped }
        ]
      } (persisted := !deduped)

  | .inboxRead addr? after? lim =>
    let addr := addr?.getD actor.address
    unless actor.controls addr do
      return RpcResponse.failure reqId .unauthorized s!"actor '{actor.address}' cannot read inbox '{addr}'"
    srv.state.atomically do
      let st ← get
      let r := st.inbox.readInbox addr after? lim
      return RpcResponse.success reqId {
        summary := s!"{r.messages.length} message(s) (cursor={r.cursor}, next={r.next}, latest={r.latest})"
        fields := [
          { key := "address", val := r.address },
          { key := "cursor", val := toString r.cursor },
          { key := "next", val := toString r.next },
          { key := "more", val := toString r.more },
          { key := "latest", val := toString r.latest }
        ]
        items := r.messages.map fun m => s!"#{m.seq} [{m.kind.render}] {m.sender}->{m.recipient}: {m.body}"
      }

  | .inboxAck addr? cursor =>
    let addr := addr?.getD actor.address
    unless actor.controls addr do
      return RpcResponse.failure reqId .unauthorized s!"actor '{actor.address}' cannot ack inbox '{addr}'"
    srv.state.atomically do
      let st ← get
      match st.inbox.ackInbox addr cursor with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (ib', nextCur) =>
        set { st with inbox := ib' }
        return RpcResponse.success reqId {
          summary := s!"acked inbox '{addr}' to cursor {nextCur}"
          fields := [{ key := "cursor", val := toString nextCur }]
        } (persisted := true)

  | .submitLane laneId =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may submit lanes to repository"
    -- P1-7: Acquire per-lane submit lock + snapshot version atomically so concurrent writes or
    -- concurrent submissions cannot race against the journaled transaction!
    let laneSnap? ← srv.state.atomically do
      let st ← get
      if st.submittingLanes.contains laneId then
        pure (Except.error (.staleSource, s!"lane '{laneId}' is already being submitted"))
      else
        match st.lanes[laneId]? with
        | none => pure (Except.error (.laneNotFound, s!"unknown lane '{laneId}'"))
        | some lrec =>
          if lrec.state == .submitted || lrec.state == .discarded then
            pure (Except.error (.laneClosed, s!"LANE_CLOSED: lane '{laneId}' is '{lrec.state.render}'"))
          else
            set { st with submittingLanes := st.submittingLanes.insert laneId }
            pure (Except.ok (lrec.version, lrec.files.toList, lrec.deleted.toList))
    let (snapVersion, filePairs, delPaths) ← match laneSnap? with
      | .ok p => pure p
      | .error (c, m) => return RpcResponse.failure reqId c m
    let allPaths := (filePairs.map Prod.fst) ++ delPaths
    try
      let txRes ← runJournaledTransaction srv.homeDir srv.repoRoot .submit laneId laneId none allPaths do
        for (rel, txt) in filePairs do
          match ← ensureConfinedPath srv.repoRoot rel with
          | .error se => throw (IO.userError (toString se))
          | .ok absP => atomicWriteBytesDurable absP txt.toUTF8
        for rel in delPaths do
          match ← ensureConfinedPath srv.repoRoot rel with
          | .error se => throw (IO.userError (toString se))
          | .ok absP =>
            if ← absP.pathExists then IO.FS.removeFile absP
      match txRes with
      | .error e => return RpcResponse.failure reqId .journalError e
      | .ok () =>
        let commitRes ← srv.state.atomically do
          let st ← get
          match st.lanes[laneId]? with
          | none => pure (Except.error (.laneNotFound, s!"lane '{laneId}' vanished during submit"))
          | some lrec =>
            if lrec.version != snapVersion || lrec.state == .submitted || lrec.state == .discarded then
              pure (Except.error (.staleSource, s!"lane '{laneId}' state/version changed concurrently during submit"))
            else
              let lanes' := st.lanes.insert laneId { lrec with state := .submitted, version := lrec.version + 1 }
              let tokens' := st.tokens.retireLaneTokens lanes' laneId "submitted"
              let resPool' := reclaimLaneResources st lanes' laneId
              set { st with lanes := lanes', tokens := tokens', resPool := resPool' }
              pure (Except.ok ())
        match commitRes with
        | .error (c, m) => return RpcResponse.failure reqId c m
        | .ok () =>
          return RpcResponse.success reqId {
            summary := s!"submitted lane '{laneId}' ({allPaths.length} path(s))"
            items := allPaths
          } (persisted := true)
    finally
      srv.state.atomically do
        let st ← get
        set { st with submittingLanes := st.submittingLanes.erase laneId }

  | .recoverJournals =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only owner may trigger journal recovery"
    match ← recoverPendingJournals srv.homeDir srv.repoRoot with
    | .error e => return RpcResponse.failure reqId .journalError e
    | .ok acts =>
      let items := acts.toList.map fun a => match a with
        | .discardedIncomplete k jid => s!"discarded_incomplete:{k.dirName}/{jid}"
        | .rolledBackComplete k jid n => s!"rolled_back:{k.dirName}/{jid}:{n}"
      return RpcResponse.success reqId { summary := s!"recovered {acts.size} journal(s)", items }

  | .frontCreate frontId owner goal parentFront? =>
    let res ← srv.state.atomically do
      let st ← get
      if st.lanes.contains frontId then
        return Except.error (.usageError, s!"lane '{frontId}' already exists")
      match st.fronts.createFront actor frontId owner goal parentFront? with
      | .error err => return Except.error err
      | .ok (fronts', fr) =>
        let parentCid : Address := match parentFront? with
          | some pf => (findWorkspace st.store pf).getD rootCommit.commitId
          | none => (findWorkspace st.store "default").getD rootCommit.commitId
        match newCommitOp st.store frontId [parentCid] s!"front:{frontId}: {goal}" with
        | .error se => return Except.error (.internalError, storeErrorMsg se)
        | .ok (store', commit) =>
          let parentLane? := parentFront?
          let (pFiles, pBase, pDel) := match parentLane?.bind (fun pl => st.lanes[pl]?) with
            | some plRec => (plRec.files, plRec.baseFiles, plRec.deleted)
            | none => (({} : Std.HashMap String String), ({} : Std.HashMap String String), ({} : Std.HashSet String))
          let lrec : LaneRecord := {
            laneId := frontId
            parentLane?
            state := .active
            files := pFiles
            baseFiles := pBase
            deleted := pDel
          }
          set { st with lanes := st.lanes.insert frontId lrec, store := store', fronts := fronts' }
          return Except.ok (fr, commit, store'.oplog.head?)
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (fr, commit, op?) =>
      persistStoreObjects srv.homeDir none (some commit) op?
      return RpcResponse.success reqId {
        summary := s!"created front '{fr.frontId}' (owner={fr.owner}, ws={fr.workspaceName})"
        fields := [
          { key := "front", val := fr.frontId },
          { key := "owner", val := fr.owner },
          { key := "goal", val := fr.goal },
          { key := "workspace", val := fr.workspaceName },
          { key := "commit_id", val := hexOfBytes commit.commitId.hash },
          { key := "change_id", val := hexOfBytes commit.changeId.hash }
        ]
        digest? := some commit.commitId
      } (persisted := true)

  | .frontList =>
    srv.state.atomically do
      let st ← get
      let allFronts := st.fronts.listAll
      let items := allFronts.map fun fr =>
        let wsCid := (findWorkspace st.store fr.workspaceName).getD rootCommit.commitId
        let declCnt := (treeOfCommitId st.store wsCid).length
        let agList := ",".intercalate (fr.agents.map fun a => s!"{a.agentName}:{a.status.render}")
        s!"{fr.frontId} [{fr.state.render}] owner={fr.owner} decls={declCnt} agents=[{agList}] goal={fr.goal}"
      return RpcResponse.success reqId {
        summary := s!"{allFronts.length} front(s)"
        items
      }

  | .frontStatus frontId =>
    srv.state.atomically do
      let st ← get
      let some fr := st.fronts.find? frontId
        | return RpcResponse.failure reqId .laneNotFound s!"unknown front '{frontId}'"
      let wsCid := (findWorkspace st.store fr.workspaceName).getD rootCommit.commitId
      let entries := treeOfCommitId st.store wsCid
      let confCnt := (treeConflicts entries).length
      let chId := match findCommit st.store wsCid with
        | some c => hexOfBytes c.changeId.hash
        | none => ""
      let agentItems := fr.agents.map fun a =>
        s!"agent {a.agentName} ({a.participant}) ws={a.workspaceName} [{a.status.render}] activity={a.activity} build=[{a.lastBuildSummary}] test=[{a.lastTestSummary}]"
      let pol := st.approvals.policyOf frontId
      let pendCnt := st.approvals.pendingCount (some frontId)
      return RpcResponse.success reqId {
        summary := s!"front '{fr.frontId}' [{fr.state.render}] policy={pol.render} pending_approvals={pendCnt} decls={entries.length} conflicts={confCnt} agents={fr.agents.length}"
        fields := [
          { key := "front", val := fr.frontId },
          { key := "owner", val := fr.owner },
          { key := "goal", val := fr.goal },
          { key := "state", val := fr.state.render },
          { key := "approval_policy", val := pol.render },
          { key := "pending_approvals", val := toString pendCnt },
          { key := "workspace", val := fr.workspaceName },
          { key := "decls", val := toString entries.length },
          { key := "conflicts", val := toString confCnt },
          { key := "commit_id", val := hexOfBytes wsCid.hash },
          { key := "change_id", val := chId },
          { key := "last_build", val := fr.lastBuildSummary },
          { key := "last_test", val := fr.lastTestSummary }
        ]
        items := agentItems
        digest? := some wsCid
      }

  | .frontAgentRegister frontId agentName participant task =>
    let secretTok ← generateCsprngToken
    let res ← srv.state.atomically do
      let st ← get
      match st.fronts.registerAgent actor st.lanes frontId agentName participant task with
      | .error err => return Except.error err
      | .ok (fronts', _fr', sess) =>
        let childLane := sess.laneId
        if st.lanes.contains childLane then
          return Except.error (.usageError, s!"lane '{childLane}' already exists")
        let some parentLane := st.lanes[frontId]?
          | return Except.error (.laneNotFound, s!"parent lane '{frontId}' not found")
        unless parentLane.state == .active do
          return Except.error (.laneClosed, s!"LANE_CLOSED: parent lane '{frontId}' is '{parentLane.state.render}'")
        let parentCid := (findWorkspace st.store frontId).getD rootCommit.commitId
        match newCommitOp st.store childLane [parentCid] s!"agent:{frontId}/{agentName}: {task}" with
        | .error se => return Except.error (.internalError, storeErrorMsg se)
        | .ok (store', commit) =>
          let childRec : LaneRecord := {
            laneId := childLane
            parentLane? := some frontId
            state := .active
            files := parentLane.files
            baseFiles := parentLane.baseFiles
            deleted := parentLane.deleted
          }
          let lanes' := st.lanes.insert childLane childRec
          match st.tokens.mintTokenWithSecret secretTok childLane participant agentName with
          | .error err => return Except.error err
          | .ok (tokens', tok) =>
            let fronts'' := fronts'.recordWorkspaceOutcome childLane none none none (some commit.commitId)
            set { st with lanes := lanes', tokens := tokens', store := store', fronts := fronts'' }
            return Except.ok (sess, tok, commit, store'.oplog.head?)
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (sess, tok, commit, op?) =>
      persistStoreObjects srv.homeDir none (some commit) op?
      return RpcResponse.success reqId {
        summary := s!"registered agent '{sess.agentName}' on front '{frontId}' (ws={sess.workspaceName})"
        fields := [
          { key := "front", val := frontId },
          { key := "agent", val := sess.agentName },
          { key := "participant", val := sess.participant },
          { key := "lane", val := sess.laneId },
          { key := "workspace", val := sess.workspaceName },
          { key := "token", val := tok.token },
          { key := "commit_id", val := hexOfBytes commit.commitId.hash },
          { key := "change_id", val := hexOfBytes commit.changeId.hash }
        ]
        digest? := some commit.commitId
      } (persisted := true)

  | .frontAgentUpdate frontId agentName statusStr activity =>
    let some status := AgentStatus.ofString? statusStr
      | return RpcResponse.failure reqId .usageError
          s!"unknown agent status '{statusStr}' (expected idle|working|compiling|testing|blocked|done|failed)"
    srv.state.atomically do
      let st ← get
      match st.fronts.updateAgent actor st.lanes frontId agentName status activity with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (fronts', sess) =>
        set { st with fronts := fronts' }
        return RpcResponse.success reqId {
          summary := s!"updated {frontId}/{agentName}: [{sess.status.render}] {sess.activity}"
          fields := [
            { key := "front", val := frontId },
            { key := "agent", val := agentName },
            { key := "status", val := sess.status.render },
            { key := "activity", val := sess.activity }
          ]
        } (persisted := true)

  | .frontMergeAgent frontId agentName =>
    let res ← srv.state.atomically do
      let st ← get
      unless FrontStore.canManageFront actor st.lanes frontId do
        return Except.error (.unauthorized, s!"actor '{actor.address}' cannot merge into front '{frontId}'")
      let some fr := st.fronts.find? frontId
        | return Except.error (.laneNotFound, s!"unknown front '{frontId}'")
      let some sess := FrontStore.findAgent? fr agentName
        | return Except.error (.usageError, s!"agent '{agentName}' not found on front '{frontId}'")
      let some frontCid := findWorkspace st.store fr.workspaceName
        | return Except.error (.laneNotFound, s!"front workspace '{fr.workspaceName}' missing")
      let some agentCid := findWorkspace st.store sess.workspaceName
        | return Except.error (.laneNotFound, s!"agent workspace '{sess.workspaceName}' missing")
      -- 3-way semantic merge via JJ `newCommitOp` with both `[frontCid, agentCid]` as parents!
      match newCommitOp st.store fr.workspaceName [frontCid, agentCid]
          s!"merge {sess.workspaceName} into {fr.workspaceName}" with
      | .error se => return Except.error (.internalError, storeErrorMsg se)
      | .ok (store', mergeCommit) =>
        let entries := treeOfCommitId store' mergeCommit.commitId
        let confs := treeConflicts entries
        let fronts' := st.fronts.recordWorkspaceOutcome fr.workspaceName none none none (some mergeCommit.commitId)
        set { st with store := store', fronts := fronts' }
        return Except.ok (mergeCommit, entries.length, confs, store'.oplog.head?)
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (mergeCommit, declCnt, confs, op?) =>
      persistStoreObjects srv.homeDir none (some mergeCommit) op?
      let confNames := confs.map (·.name)
      return RpcResponse.success reqId {
        summary := if confs.isEmpty then
          s!"cleanly merged '{agentName}' into front '{frontId}' ({declCnt} decls, 0 conflicts)"
        else
          s!"merged '{agentName}' into front '{frontId}' with {confs.length} semantic conflict(s)"
        fields := [
          { key := "front", val := frontId },
          { key := "agent", val := agentName },
          { key := "commit_id", val := hexOfBytes mergeCommit.commitId.hash },
          { key := "change_id", val := hexOfBytes mergeCommit.changeId.hash },
          { key := "decls", val := toString declCnt },
          { key := "conflicts", val := toString confs.length }
        ]
        items := confNames
        digest? := some mergeCommit.commitId
      } (persisted := true)

  | .storePutDecl workspace sExpr desc =>
    let decl ← match parseSinglePreDecl sExpr with
      | .error e => return RpcResponse.failure reqId .usageError s!"storePutDecl: {e}"
      | .ok d => pure d
    let res ← srv.state.atomically do
      let st ← get
      unless FrontStore.canWriteWorkspace actor st.lanes workspace do
        return Except.error (.unauthorized, s!"actor '{actor.address}' cannot mutate workspace '{workspace}'")
      match putDeclOp st.store workspace decl with
      | .error se => return Except.error (.usageError, storeErrorMsg se)
      | .ok (store1, commit1, declHash, changed) =>
        let (store2, finalCommit) :=
          if !desc.isEmpty && changed then
            match describeOp store1 workspace desc with
            | .ok pair => pair
            | .error _ => (store1, commit1)
          else (store1, commit1)
        let fronts' := st.fronts.recordWorkspaceOutcome workspace none none none (some finalCommit.commitId)
        set { st with store := store2, fronts := fronts' }
        return Except.ok (decl, declHash, finalCommit, changed, store2.oplog.head?)
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (d, dh, commit, changed, op?) =>
      persistStoreObjects srv.homeDir (some (dh, d)) (some commit) op?
      return RpcResponse.success reqId {
        summary := s!"put '{preDeclName d}' in workspace '{workspace}' (changed={changed})"
        fields := [
          { key := "workspace", val := workspace },
          { key := "declaration", val := preDeclName d },
          { key := "changed", val := toString changed },
          { key := "decl_hash", val := hexOfBytes dh.hash },
          { key := "commit_id", val := hexOfBytes commit.commitId.hash },
          { key := "change_id", val := hexOfBytes commit.changeId.hash }
        ]
        digest? := some dh
      } (persisted := changed)

  | .storeListDecls workspace =>
    srv.state.atomically do
      let st ← get
      let some cid := findWorkspace st.store workspace
        | return RpcResponse.failure reqId .laneNotFound s!"unknown store workspace '{workspace}'"
      let entries := treeOfCommitId st.store cid
      let items := entries.map fun e => match e.val with
        | .resolved h => s!"resolved {e.name} #{(hexOfBytes h.hash).take 16}"
        | .conflict _ sides => s!"CONFLICT {e.name} ({sides.length} sides)"
      return RpcResponse.success reqId {
        summary := s!"{entries.length} declaration(s) in workspace '{workspace}'"
        fields := [
          { key := "workspace", val := workspace },
          { key := "commit_id", val := hexOfBytes cid.hash },
          { key := "count", val := toString entries.length }
        ]
        items
        digest? := some cid
      }

  | .storeDiff leftWs rightWs =>
    srv.state.atomically do
      let st ← get
      let some lcid := findWorkspace st.store leftWs
        | return RpcResponse.failure reqId .laneNotFound s!"unknown left workspace '{leftWs}'"
      let some rcid := findWorkspace st.store rightWs
        | return RpcResponse.failure reqId .laneNotFound s!"unknown right workspace '{rightWs}'"
      let diffs := diffSemTrees (treeOfCommitId st.store lcid) (treeOfCommitId st.store rcid)
      let items := diffs.map fun d =>
        let tag := match d.kind with
          | .added _ => "+"
          | .removed _ => "-"
          | .modified _ _ => "~"
          | .conflicted _ => "!"
        s!"{tag} {d.name}"
      return RpcResponse.success reqId {
        summary := s!"{diffs.length} semantic change(s) between '{leftWs}' and '{rightWs}'"
        fields := [
          { key := "left", val := leftWs },
          { key := "right", val := rightWs },
          { key := "changes", val := toString diffs.length }
        ]
        items
      }

  | .storeUndo workspace =>
    let res ← srv.state.atomically do
      let st ← get
      unless FrontStore.canWriteWorkspace actor st.lanes workspace do
        return Except.error (.unauthorized, s!"actor '{actor.address}' cannot undo workspace '{workspace}'")
      let some curCid := findWorkspace st.store workspace
        | return Except.error (.laneNotFound, s!"unknown store workspace '{workspace}'")
      let some curCommit := findCommit st.store curCid
        | return Except.error (.internalError, "working-copy commit missing")
      -- Workspace-scoped undo: rewind strictly this workspace to its previous predecessor commit
      -- (never clobbering sibling agents' concurrent workspaces!).
      match curCommit.predecessors with
      | prevCid :: _ =>
        match editCommitOp st.store workspace prevCid with
        | .error se => return Except.error (.usageError, storeErrorMsg se)
        | .ok (store', restored) =>
          let fronts' := st.fronts.recordWorkspaceOutcome workspace none none none (some restored.commitId)
          set { st with store := store', fronts := fronts' }
          return Except.ok (restored, store'.oplog.head?)
      | [] =>
        match curCommit.parents with
        | parentCid :: _ =>
          if parentCid == rootCommit.commitId then
            return Except.error (.usageError, s!"workspace '{workspace}' has no previous revision to undo")
          match editCommitOp st.store workspace parentCid with
          | .error se => return Except.error (.usageError, storeErrorMsg se)
          | .ok (store', restored) =>
            let fronts' := st.fronts.recordWorkspaceOutcome workspace none none none (some restored.commitId)
            set { st with store := store', fronts := fronts' }
            return Except.ok (restored, store'.oplog.head?)
        | [] =>
          return Except.error (.usageError, s!"workspace '{workspace}' has no previous revision to undo")
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (restored, op?) =>
      persistStoreObjects srv.homeDir none (some restored) op?
      return RpcResponse.success reqId {
        summary := s!"undid workspace '{workspace}' to commit {(hexOfBytes restored.commitId.hash).take 16}"
        fields := [
          { key := "workspace", val := workspace },
          { key := "commit_id", val := hexOfBytes restored.commitId.hash },
          { key := "change_id", val := hexOfBytes restored.changeId.hash }
        ]
        digest? := some restored.commitId
      } (persisted := true)

  | .storeResolveConflict workspace sExpr =>
    let decl ← match parseSinglePreDecl sExpr with
      | .error e => return RpcResponse.failure reqId .usageError s!"storeResolveConflict: {e}"
      | .ok d => pure d
    let res ← srv.state.atomically do
      let st ← get
      unless FrontStore.canWriteWorkspace actor st.lanes workspace do
        return Except.error (.unauthorized, s!"actor '{actor.address}' cannot resolve conflicts in '{workspace}'")
      match resolveConflictOp st.store workspace decl with
      | .error se => return Except.error (.usageError, storeErrorMsg se)
      | .ok (store', commit, dh) =>
        let fronts' := st.fronts.recordWorkspaceOutcome workspace none none none (some commit.commitId)
        set { st with store := store', fronts := fronts' }
        return Except.ok (decl, dh, commit, store'.oplog.head?)
    match res with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (d, dh, commit, op?) =>
      persistStoreObjects srv.homeDir (some (dh, d)) (some commit) op?
      return RpcResponse.success reqId {
        summary := s!"resolved conflict on '{preDeclName d}' in workspace '{workspace}'"
        fields := [
          { key := "workspace", val := workspace },
          { key := "declaration", val := preDeclName d },
          { key := "decl_hash", val := hexOfBytes dh.hash },
          { key := "commit_id", val := hexOfBytes commit.commitId.hash }
        ]
        digest? := some dh
      } (persisted := true)

  | .devCompile targetKind target rootConst mode frontend =>
    let effMode := if mode.isEmpty then "exe" else mode
    let effFe := if frontend.isEmpty then "native" else frontend
    let compileRes ←
      if targetKind == "workspace" then
        let repoSnap ← srv.state.atomically do pure (← get).store
        compileWorkspace srv.toolchain srv.repoRoot repoSnap target rootConst effMode effFe
      else if targetKind == "lane-file" then
        match splitLaneTarget target with
        | none => pure (.error "devCompile lane-file expects target '<laneId>:<relPath>'")
        | some (lid, relPath) =>
          match ← srv.readLaneFile lid relPath with
          | .error (_, m) => pure (.error m)
          | .ok src => compileLaneLeanSource srv.toolchain srv.repoRoot target src rootConst effMode effFe
      else if targetKind == "ixe" then
        match splitLaneTarget target with
        | none => pure (.error "devCompile ixe expects target '<laneId>:<relPath>'")
        | some (_lid, relPath) =>
          match ← ensureConfinedPath srv.repoRoot relPath with
          | .error se => pure (.error (toString se))
          | .ok absP => compileConfinedIxe srv.toolchain absP target rootConst effMode
      else
        pure (.error s!"unknown targetKind '{targetKind}' (expected workspace|lane-file|ixe)")
    match compileRes with
    | .error e => return RpcResponse.failure reqId .elabFailed e
    | .ok (res, wdir) =>
      cleanupWorkDir wdir
      let wsTrack := if targetKind == "workspace" then target else (splitLaneTarget target).map Prod.fst |>.getD target
      srv.state.atomically do
        let st ← get
        let fronts' := st.fronts.recordWorkspaceOutcome wsTrack
          (some res.stats.summary) (some res.artifactDigest) none none
        set { st with fronts := fronts' }
      return RpcResponse.success reqId {
        summary := s!"compiled '{rootConst}' ({res.mode}/{res.frontend}): {res.stats.summary}"
        fields := [
          { key := "root", val := res.rootConst },
          { key := "mode", val := res.mode },
          { key := "frontend", val := res.frontend },
          { key := "units", val := toString res.stats.units },
          { key := "addr_hits", val := toString res.stats.addrHits },
          { key := "template_hits", val := toString res.stats.templateHits },
          { key := "misses", val := toString res.stats.misses },
          { key := "total_ms", val := res.stats.totalMs },
          { key := "bytes", val := toString res.artifactBytes },
          { key := "cache_dir", val := srv.toolchain.cacheDir.toString }
        ]
        digest? := some res.artifactDigest
      } (persisted := false)

  | .devTest targetKind target rootConst mode frontend runArgs expected? =>
    let effMode := if mode.isEmpty then "exe" else mode
    let effFe := if frontend.isEmpty then "native" else frontend
    let compileRes ←
      if targetKind == "workspace" then
        let repoSnap ← srv.state.atomically do pure (← get).store
        compileWorkspace srv.toolchain srv.repoRoot repoSnap target rootConst effMode effFe
      else if targetKind == "lane-file" then
        match splitLaneTarget target with
        | none => pure (.error "devTest lane-file expects target '<laneId>:<relPath>'")
        | some (lid, relPath) =>
          match ← srv.readLaneFile lid relPath with
          | .error (_, m) => pure (.error m)
          | .ok src => compileLaneLeanSource srv.toolchain srv.repoRoot target src rootConst effMode effFe
      else if targetKind == "ixe" then
        match splitLaneTarget target with
        | none => pure (.error "devTest ixe expects target '<laneId>:<relPath>'")
        | some (_lid, relPath) =>
          match ← ensureConfinedPath srv.repoRoot relPath with
          | .error se => pure (.error (toString se))
          | .ok absP => compileConfinedIxe srv.toolchain absP target rootConst effMode
      else
        pure (.error s!"unknown targetKind '{targetKind}' (expected workspace|lane-file|ixe)")
    match compileRes with
    | .error e => return RpcResponse.failure reqId .elabFailed e
    | .ok (comp, wdir) =>
      let benchAttBefore? ← srv.state.atomically do
        pure (checkBenchAttestation (← get).resPool actor)
      let testRes ← try
          runCompiledTest srv.toolchain comp target runArgs expected? wdir
        finally
          cleanupWorkDir wdir
      match testRes with
      | .error e => return RpcResponse.failure reqId .internalError e
      | .ok tr =>
        let wsTrack := if targetKind == "workspace" then target else (splitLaneTarget target).map Prod.fst |>.getD target
        let testSummary := s!"{if tr.matched then "PASS" else "FAIL"} ({tr.sandboxMode}) out='{tr.stdout.take 80}'"
        let benchAttAfter? ← srv.state.atomically do
          let st ← get
          let fronts' := st.fronts.recordWorkspaceOutcome wsTrack
            (some tr.compile.stats.summary) (some tr.compile.artifactDigest) (some testSummary) none
          set { st with fronts := fronts' }
          pure (checkBenchAttestation st.resPool actor)
        let verifiedBenchAtt? : Option BenchAttestation :=
          match benchAttBefore?, benchAttAfter? with
          | some a1, some a2 => if a1 == a2 then some a2 else none
          | _, _ => none
        let benchFields : List RpcField := match verifiedBenchAtt? with
          | some att => [
              { key := "bench_quiet_attestation", val := "verified" },
              { key := "bench_epoch", val := toString att.benchEpoch },
              { key := "bench_holder", val := att.holder },
              { key := "bench_exclusive_cores", val := renderHexMask att.exclusiveCoreMask },
              { key := "bench_housekeeping_mask", val := renderHexMask att.housekeepingMask },
              { key := "competing_compute_throttled", val := "true" }
            ]
          | none => [
              { key := "bench_quiet_attestation", val := "none" }
            ]
        let fields : List RpcField := [
          { key := "root", val := tr.compile.rootConst },
          { key := "sandbox", val := tr.sandboxMode },
          { key := "exit_code", val := toString tr.exitCode },
          { key := "stdout", val := tr.stdout },
          { key := "matched", val := toString tr.matched },
          { key := "units", val := toString tr.compile.stats.units },
          { key := "addr_hits", val := toString tr.compile.stats.addrHits },
          { key := "template_hits", val := toString tr.compile.stats.templateHits },
          { key := "misses", val := toString tr.compile.stats.misses },
          { key := "total_ms", val := tr.compile.stats.totalMs }
        ] ++ (match tr.slabsFree? with | some m => [{ key := "memstat", val := m }] | none => []) ++ benchFields
        if tr.matched then
          return RpcResponse.success reqId {
            summary := s!"PASS [{tr.sandboxMode}] {tr.compile.rootConst} => {tr.stdout} ({tr.compile.stats.summary})"
            fields
            digest? := some tr.compile.artifactDigest
          }
        else
          return RpcResponse.failure reqId .policyFailed
            s!"FAIL [{tr.sandboxMode}] {tr.compile.rootConst}: exit={tr.exitCode} stdout='{tr.stdout}' stderr='{tr.stderr}'"
            { fields, digest? := some tr.compile.artifactDigest }

  | .frontSetPolicy frontId policyStr =>
    let some pol := FrontApprovalPolicy.ofString? policyStr
      | return RpcResponse.failure reqId .usageError
          s!"unknown approval policy '{policyStr}' (expected require-owner|auto-questions|closed)"
    srv.state.atomically do
      let st ← get
      let some fr := st.fronts.find? frontId
        | return RpcResponse.failure reqId .laneNotFound s!"unknown front '{frontId}'"
      match st.approvals.setPolicy actor st.lanes fr pol with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok app' =>
        set { st with approvals := app' }
        return RpcResponse.success reqId {
          summary := s!"set front '{frontId}' approval policy to '{pol.render}'"
          fields := [
            { key := "front", val := frontId },
            { key := "approval_policy", val := pol.render }
          ]
        } (persisted := true)

  | .frontAskAgent frontId agentName kindStr body =>
    let some kind := InteractionKind.ofString? kindStr
      | return RpcResponse.failure reqId .usageError
          s!"unknown interaction kind '{kindStr}' (expected question|info|suggestion|request)"
    srv.state.atomically do
      let st ← get
      let some fr := st.fronts.find? frontId
        | return RpcResponse.failure reqId .laneNotFound s!"unknown front '{frontId}'"
      match st.approvals.submitInteraction st.inbox actor st.lanes fr agentName kind body with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (app', ib', rec) =>
        set { st with approvals := app', inbox := ib' }
        return RpcResponse.success reqId {
          summary := s!"interaction #{rec.id} [{rec.status.render}] {rec.sender} -> {rec.frontId}/{rec.targetAgent} ({rec.kind.render})"
          fields := [
            { key := "id", val := toString rec.id },
            { key := "front", val := rec.frontId },
            { key := "target_agent", val := rec.targetAgent },
            { key := "target_addr", val := rec.targetAddr },
            { key := "sender", val := rec.sender },
            { key := "kind", val := rec.kind.render },
            { key := "status", val := rec.status.render },
            { key := "inbox_seq", val := match rec.inboxSeq? with | some n => toString n | none => "" }
          ]
        } (persisted := true)

  | .frontApprovals frontId? pendingOnly =>
    srv.state.atomically do
      let st ← get
      let recs := st.approvals.listAll frontId? pendingOnly
      let items := recs.map fun r =>
        let decPart := match r.decidedBy? with | some d => s!" by={d}" | none => ""
        let seqPart := match r.inboxSeq? with | some n => s!" inbox_seq={n}" | none => ""
        s!"#{r.id} [{r.status.render}] {r.frontId}/{r.targetAgent} ({r.kind.render}) from={r.sender}{decPart}{seqPart}: {r.body}"
      return RpcResponse.success reqId {
        summary := s!"{recs.length} interaction(s) (pending_only={pendingOnly})"
        fields := [
          { key := "count", val := toString recs.length },
          { key := "pending_total", val := toString (st.approvals.pendingCount frontId?) }
        ]
        items
      }

  | .frontDecideApproval interactionId approve note =>
    srv.state.atomically do
      let st ← get
      match st.approvals.decideInteraction st.inbox actor st.lanes st.fronts interactionId approve note with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (app', ib', rec) =>
        set { st with approvals := app', inbox := ib' }
        return RpcResponse.success reqId {
          summary := s!"interaction #{rec.id} {rec.status.render} (target={rec.frontId}/{rec.targetAgent})"
          fields := [
            { key := "id", val := toString rec.id },
            { key := "front", val := rec.frontId },
            { key := "target_agent", val := rec.targetAgent },
            { key := "target_addr", val := rec.targetAddr },
            { key := "status", val := rec.status.render },
            { key := "decided_by", val := rec.decidedBy?.getD "" },
            { key := "note", val := rec.decisionNote },
            { key := "inbox_seq", val := match rec.inboxSeq? with | some n => toString n | none => "" }
          ]
        } (persisted := true)

  | .specAudit workspace declName =>
    let repoSnap ← srv.state.atomically do pure (← get).store
    match auditWorkspaceDecl repoSnap workspace declName loaded? with
    | .error e => return RpcResponse.failure reqId .declarationNotFound e
    | .ok rep =>
      let statusTag :=
        if rep.inConflict then "CONFLICT"
        else if !rep.elabOk then "ELAB_ERROR"
        else if rep.standardAxiomsOnly then "STANDARD_AXIOMS_ONLY"
        else s!"NON_STANDARD_OR_SORRY({rep.sorryStatus})"
      let fields : List RpcField := [
        { key := "workspace", val := rep.workspace },
        { key := "declaration", val := rep.declName },
        { key := "decl_kind", val := rep.declKind },
        { key := "decl_hash", val := hexOfBytes rep.declHash.hash },
        { key := "commit_id", val := hexOfBytes rep.commitId.hash },
        { key := "tree_hash", val := hexOfBytes rep.treeHash.hash },
        { key := "render_context_digest", val := hexOfBytes rep.renderContextDig.hash },
        { key := "in_conflict", val := toString rep.inConflict },
        { key := "elab_ok", val := toString rep.elabOk },
        { key := "elab_error", val := rep.elabError },
        { key := "elaborated_kind", val := rep.elaboratedKind },
        { key := "elaborated_type", val := rep.elaboratedType },
        { key := "ixon_const_addr", val := match rep.ixonConstAddr? with | some a => hexOfBytes a.hash | none => "" },
        { key := "elab_claim_digest", val := match rep.elabClaimDigest? with | some a => hexOfBytes a.hash | none => "" },
        { key := "sorry_status", val := rep.sorryStatus },
        { key := "standard_axioms_only", val := toString rep.standardAxiomsOnly },
        { key := "axioms", val := ",".intercalate rep.axioms },
        { key := "dependencies", val := ",".intercalate rep.dependencies },
        { key := "dependents", val := ",".intercalate rep.dependents },
        { key := "policy_failures", val := ",".intercalate rep.policyFailures },
        { key := "ixsy_text", val := rep.ixsyPreDeclText },
        { key := "surface_lean", val := rep.surfaceLeanText }
      ]
      let items :=
        (rep.dependencies.map ("dep:" ++ ·)) ++
        (rep.dependents.map ("rdep:" ++ ·)) ++
        (rep.axioms.map ("axiom:" ++ ·))
      return RpcResponse.success reqId {
        summary := s!"[{statusTag}] {rep.declKind} {rep.declName} : {if rep.elaboratedType.isEmpty then "(unelaborated)" else rep.elaboratedType}"
        fields
        items
        digest? := rep.ixonConstAddr?.orElse (fun _ => some rep.declHash)
      }

  | .frontDashboard =>
    srv.state.atomically do
      let st ← get
      let allFronts := st.fronts.listAll
      let totalPending := st.approvals.pendingCount none
      let items := allFronts.map fun fr =>
        let wsCid := (findWorkspace st.store fr.workspaceName).getD rootCommit.commitId
        let declCnt := (treeOfCommitId st.store wsCid).length
        let confCnt := (treeConflicts (treeOfCommitId st.store wsCid)).length
        let pol := st.approvals.policyOf fr.frontId
        let pCnt := st.approvals.pendingCount (some fr.frontId)
        let agList := ",".intercalate (fr.agents.map fun a => s!"{a.agentName}:{a.status.render}")
        s!"{fr.frontId} [{fr.state.render}] owner={fr.owner} policy={pol.render} pending={pCnt} decls={declCnt} conflicts={confCnt} agents=[{agList}] goal={fr.goal}"
      return RpcResponse.success reqId {
        summary := s!"{allFronts.length} front(s), {totalPending} pending approval(s)"
        fields := [
          { key := "fronts", val := toString allFronts.length },
          { key := "pending_approvals", val := toString totalPending },
          { key := "store_decls", val := toString st.store.decls.size },
          { key := "store_commits", val := toString st.store.commits.size },
          { key := "store_oplog", val := toString st.store.oplog.length }
        ]
        items
      }

  | .capStatus =>
    srv.state.atomically do
      let rp := (← get).resPool
      let liveCount := (rp.leases.filter (·.status.isLive)).length
      let unreadCount := (rp.mailbox.filter (!·.claimed)).length
      let benchHolder :=
        rp.bench.activeHolder?.getD ((effectiveHolder? rp .bench).getD "in-mail")
      let benchTag :=
        if rp.bench.active then s!"active({benchHolder}@e{rp.bench.benchEpoch})"
        else s!"idle({benchHolder})"
      let coreItems := rp.coreTokens.map fun tok =>
        let effHolder := (effectiveHolder? rp (.coreSet tok.tokId)).getD "in-mail"
        let leaseTag := match activeLeaseFor? rp (.coreSet tok.tokId) with
          | some l => s!"#{l.leaseId}:{l.status.render}"
          | none   => "none"
        s!"core|{tok.tokId}|{tok.owner}|{renderHexMask tok.mask}|{effHolder}|{leaseTag}"
      let gpuItems := rp.gpus.map fun g =>
        let effHolder := (effectiveHolder? rp (.gpu g.gpuId)).getD "in-mail"
        let leaseTag := match activeLeaseFor? rp (.gpu g.gpuId) with
          | some l => s!"#{l.leaseId}:{l.status.render}"
          | none   => "none"
        s!"gpu|{g.gpuId}|{g.owner}|{g.vramEpoch}|{g.scrubCount}|{g.quiesced}|{effHolder}|{leaseTag}"
      let leaseItems := rp.leases.map fun l =>
        s!"lease|{l.leaseId}|{l.resource.render}|{l.lender}|{l.borrower}|{l.issuedTick}|{l.expiresAtTick}|{l.status.render}"
      let mailItems := rp.mailbox.map fun m =>
        s!"mail|{m.mailId}|{m.fromAddr}|{m.toAddr}|{m.sentTick}|{m.claimed}|{m.kind.render}"
      return RpcResponse.success reqId {
        summary := s!"cores={rp.numCores} (hk={renderHexMask rp.housekeepingMask} compute={renderHexMask rp.computeMask}) bench={benchTag} gpus={rp.gpus.length} live_leases={liveCount} tick={rp.currentTick}"
        fields := [
          { key := "num_cores", val := toString rp.numCores },
          { key := "housekeeping_count", val := toString rp.housekeepingCount },
          { key := "housekeeping_mask", val := renderHexMask rp.housekeepingMask },
          { key := "compute_mask", val := renderHexMask rp.computeMask },
          { key := "bench_owner", val := rp.bench.owner },
          { key := "bench_active", val := toString rp.bench.active },
          { key := "bench_holder", val := benchHolder },
          { key := "bench_epoch", val := toString rp.bench.benchEpoch },
          { key := "bench_exclusive_mask", val := renderHexMask rp.bench.exclusiveCoreMask },
          { key := "current_tick", val := toString rp.currentTick },
          { key := "default_policy", val := rp.defaultPolicy.render },
          { key := "live_leases", val := toString liveCount },
          { key := "unread_mail", val := toString unreadCount }
        ]
        items := coreItems ++ gpuItems ++ leaseItems ++ mailItems
      }

  | .capInit numCores hkCount numGpus =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only server owner may initialize resource pool"
    srv.state.atomically do
      let st ← get
      match initPool numCores hkCount numGpus with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok rp' =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"initialized pool: cores={rp'.numCores} (hk={renderHexMask rp'.housekeepingMask} compute={renderHexMask rp'.computeMask}) gpus={rp'.gpus.length}"
          fields := [
            { key := "num_cores", val := toString rp'.numCores },
            { key := "housekeeping_count", val := toString rp'.housekeepingCount },
            { key := "housekeeping_mask", val := renderHexMask rp'.housekeepingMask },
            { key := "compute_mask", val := renderHexMask rp'.computeMask },
            { key := "gpus", val := toString rp'.gpus.length },
            { key := "default_policy", val := rp'.defaultPolicy.render }
          ]
        } (persisted := true)

  | .capCoreSplit tokId subMask =>
    srv.state.atomically do
      let st ← get
      match splitCoreSet st.resPool actor tokId subMask with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', tokA, tokB) =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"split core:{tokId} -> core:{tokA.tokId} ({renderHexMask tokA.mask}) + core:{tokB.tokId} ({renderHexMask tokB.mask})"
          fields := [
            { key := "tok_a", val := toString tokA.tokId },
            { key := "tok_b", val := toString tokB.tokId },
            { key := "mask_a", val := renderHexMask tokA.mask },
            { key := "mask_b", val := renderHexMask tokB.mask },
            { key := "owner", val := tokA.owner }
          ]
        } (persisted := true)

  | .capCoreMerge idA idB =>
    srv.state.atomically do
      let st ← get
      match mergeCoreSet st.resPool actor idA idB with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', merged) =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"merged core:{idA} + core:{idB} -> core:{merged.tokId} ({renderHexMask merged.mask})"
          fields := [
            { key := "tok_id", val := toString merged.tokId },
            { key := "mask", val := renderHexMask merged.mask },
            { key := "owner", val := merged.owner }
          ]
        } (persisted := true)

  | .capBenchActivate exclusiveCoreMask =>
    srv.state.atomically do
      let st ← get
      match activateBench st.resPool actor exclusiveCoreMask with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', att) =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"activated BenchCap quiet mode (holder={att.holder}, epoch={att.benchEpoch}, cores={renderHexMask att.exclusiveCoreMask})"
          fields := [
            { key := "bench_active", val := "true" },
            { key := "holder", val := att.holder },
            { key := "bench_epoch", val := toString att.benchEpoch },
            { key := "exclusive_core_mask", val := renderHexMask att.exclusiveCoreMask },
            { key := "housekeeping_mask", val := renderHexMask att.housekeepingMask },
            { key := "competing_compute_throttled", val := toString att.competingComputeThrottled },
            { key := "lease_id", val := match att.leaseId? with | some id => toString id | none => "" }
          ]
        } (persisted := true)

  | .capBenchDeactivate =>
    srv.state.atomically do
      let st ← get
      match deactivateBench st.resPool actor with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok rp' =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"deactivated BenchCap quiet mode (epoch={rp'.bench.benchEpoch})"
          fields := [
            { key := "bench_active", val := "false" },
            { key := "bench_epoch", val := toString rp'.bench.benchEpoch }
          ]
        } (persisted := true)

  | .capGpuCheck gpuId =>
    srv.state.atomically do
      let st ← get
      match checkGpuExclusive st.resPool actor gpuId with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok gpu =>
        return RpcResponse.success reqId {
          summary := s!"exclusive access verified for gpu:{gpu.gpuId} (holder={actor.address}, vram_epoch={gpu.vramEpoch}, scrubs={gpu.scrubCount})"
          fields := [
            { key := "gpu_id", val := toString gpu.gpuId },
            { key := "owner", val := gpu.owner },
            { key := "holder", val := actor.address },
            { key := "vram_epoch", val := toString gpu.vramEpoch },
            { key := "scrub_count", val := toString gpu.scrubCount },
            { key := "quiesced", val := toString gpu.quiesced }
          ]
        }

  | .capLeaseMint borrower resourceStr ttl =>
    let some res := ResourceKey.ofString? resourceStr
      | return RpcResponse.failure reqId .usageError
          s!"invalid resource key '{resourceStr}' (expected core:<id>, gpu:<id>, or bench)"
    srv.state.atomically do
      let st ← get
      match mintLease st.resPool actor borrower res ttl with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', lease) =>
        set { st with resPool := rp' }
        let fields : List RpcField := [
          { key := "lease_id", val := toString lease.leaseId },
          { key := "resource", val := lease.resource.render },
          { key := "lender", val := lease.lender },
          { key := "borrower", val := lease.borrower },
          { key := "holder", val := lease.borrower },
          { key := "issued_tick", val := toString lease.issuedTick },
          { key := "expires_at_tick", val := toString lease.expiresAtTick },
          { key := "status", val := lease.status.render }
        ] ++ gpuScrubFields rp' res
        return RpcResponse.success reqId {
          summary := s!"minted lease #{lease.leaseId} ({lease.resource.render}) {lease.lender} -> {lease.borrower} (expires@{lease.expiresAtTick})"
          fields
        } (persisted := true)

  | .capLeaseReturn leaseId =>
    srv.state.atomically do
      let st ← get
      match returnLease st.resPool actor leaseId with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', lease, receipt) =>
        set { st with resPool := rp' }
        let fields : List RpcField := [
          { key := "lease_id", val := toString lease.leaseId },
          { key := "resource", val := lease.resource.render },
          { key := "lender", val := lease.lender },
          { key := "borrower", val := lease.borrower },
          { key := "holder", val := (effectiveHolder? rp' lease.resource).getD "" },
          { key := "status", val := lease.status.render },
          { key := "mail_id", val := toString receipt.mailId }
        ] ++ gpuScrubFields rp' lease.resource
        return RpcResponse.success reqId {
          summary := s!"returned lease #{lease.leaseId} ({lease.resource.render}) to {lease.lender} (receipt mail #{receipt.mailId})"
          fields
        } (persisted := true)

  | .capLeaseRevoke leaseId reason =>
    srv.state.atomically do
      let st ← get
      match revokeLease st.resPool actor leaseId reason with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', lease, notice) =>
        set { st with resPool := rp' }
        let fields : List RpcField := [
          { key := "lease_id", val := toString lease.leaseId },
          { key := "resource", val := lease.resource.render },
          { key := "lender", val := lease.lender },
          { key := "borrower", val := lease.borrower },
          { key := "holder", val := (effectiveHolder? rp' lease.resource).getD "" },
          { key := "status", val := lease.status.render },
          { key := "mail_id", val := toString notice.mailId },
          { key := "reason", val := reason }
        ] ++ gpuScrubFields rp' lease.resource
        return RpcResponse.success reqId {
          summary := s!"revoked lease #{lease.leaseId} ({lease.resource.render}) from {lease.borrower} (notice mail #{notice.mailId})"
          fields
        } (persisted := true)

  | .capTick delta =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only server owner may advance resource pool ticks"
    srv.state.atomically do
      let st ← get
      let (rp', expired) := advanceTick st.resPool delta
      set { st with resPool := rp' }
      let items := expired.map fun l =>
        s!"expired #{l.leaseId} {l.resource.render} borrower={l.borrower}"
      return RpcResponse.success reqId {
        summary := s!"tick -> {rp'.currentTick} ({expired.length} lease(s) expired)"
        fields := [
          { key := "current_tick", val := toString rp'.currentTick },
          { key := "expired_count", val := toString expired.length }
        ]
        items
      } (persisted := true)

  | .capReclaimAgent agentAddr =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only server owner may trigger crash reclamation"
    srv.state.atomically do
      let st ← get
      let (rp', reclaimed) := reclaimAgentOnCrash st.resPool agentAddr
      set { st with resPool := rp' }
      let items := reclaimed.map fun l =>
        let gpuInfo := match l.resource with
          | .gpu gid =>
            match findGpu? rp' gid with
            | some g => s!" vram_epoch={g.vramEpoch} scrub_count={g.scrubCount}"
            | none => ""
          | _ => ""
        s!"reclaimed #{l.leaseId} {l.resource.render} borrower={l.borrower}{gpuInfo}"
      return RpcResponse.success reqId {
        summary := s!"reclaimed {reclaimed.length} lease(s) from crashed agent '{agentAddr}' (bench_active={rp'.bench.active})"
        fields := [
          { key := "agent", val := agentAddr },
          { key := "reclaimed_count", val := toString reclaimed.length },
          { key := "bench_active", val := toString rp'.bench.active }
        ]
        items
      } (persisted := true)

  | .capMailRequest toAddr resourceStr ttl reason =>
    let some res := ResourceKey.ofString? resourceStr
      | return RpcResponse.failure reqId .usageError
          s!"invalid resource key '{resourceStr}' (expected core:<id>, gpu:<id>, or bench)"
    srv.state.atomically do
      let st ← get
      match sendRequestLease st.resPool actor toAddr res ttl reason with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', mail) =>
        set { st with resPool := rp' }
        return RpcResponse.success reqId {
          summary := s!"sent request-lease mail #{mail.mailId} ({res.render}, ttl={ttl}) to {toAddr}"
          fields := [
            { key := "mail_id", val := toString mail.mailId },
            { key := "from", val := mail.fromAddr },
            { key := "to", val := mail.toAddr },
            { key := "resource", val := res.render },
            { key := "ttl", val := toString ttl },
            { key := "reason", val := reason },
            { key := "sent_tick", val := toString mail.sentTick }
          ]
        } (persisted := true)

  | .capMailOffer borrower resourceStr ttl =>
    let some res := ResourceKey.ofString? resourceStr
      | return RpcResponse.failure reqId .usageError
          s!"invalid resource key '{resourceStr}' (expected core:<id>, gpu:<id>, or bench)"
    srv.state.atomically do
      let st ← get
      match sendOfferLease st.resPool actor borrower res ttl with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', mail, lease) =>
        set { st with resPool := rp' }
        let fields : List RpcField := [
          { key := "mail_id", val := toString mail.mailId },
          { key := "lease_id", val := toString lease.leaseId },
          { key := "resource", val := lease.resource.render },
          { key := "lender", val := lease.lender },
          { key := "borrower", val := lease.borrower },
          { key := "issued_tick", val := toString lease.issuedTick },
          { key := "expires_at_tick", val := toString lease.expiresAtTick },
          { key := "status", val := lease.status.render }
        ] ++ gpuScrubFields rp' res
        return RpcResponse.success reqId {
          summary := s!"offered lease #{lease.leaseId} ({res.render}) to {borrower} via mail #{mail.mailId} (expires@{lease.expiresAtTick})"
          fields
        } (persisted := true)

  | .capMailRead addr? unreadOnly =>
    let targetAddrRes : Except String (Option String) :=
      if actor.isOwner then
        .ok addr?
      else
        match addr? with
        | none => .ok (some actor.address)
        | some a =>
          if a == actor.address then .ok (some a)
          else .error s!"actor '{actor.address}' cannot read capability mailbox of '{a}'"
    let targetAddr? ← match targetAddrRes with
      | .ok a? => pure a?
      | .error msg => return RpcResponse.failure reqId .unauthorized msg
    srv.state.atomically do
      let rp := (← get).resPool
      let entries := readMailbox rp targetAddr? unreadOnly
      let unreadCount := (entries.filter (!·.claimed)).length
      let items := entries.map fun m =>
        s!"mail|{m.mailId}|{m.fromAddr}|{m.toAddr}|{m.sentTick}|{m.claimed}|{m.kind.render}"
      return RpcResponse.success reqId {
        summary := s!"{entries.length} capability mail message(s) (unread={unreadCount})"
        fields := [
          { key := "address", val := targetAddr?.getD "*" },
          { key := "count", val := toString entries.length },
          { key := "unread_count", val := toString unreadCount }
        ]
        items
      }

  | .capMailClaim mailId =>
    srv.state.atomically do
      let st ← get
      match claimMailLease st.resPool actor mailId with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (rp', lease) =>
        set { st with resPool := rp' }
        let fields : List RpcField := [
          { key := "mail_id", val := toString mailId },
          { key := "lease_id", val := toString lease.leaseId },
          { key := "resource", val := lease.resource.render },
          { key := "lender", val := lease.lender },
          { key := "borrower", val := lease.borrower },
          { key := "holder", val := lease.borrower },
          { key := "expires_at_tick", val := toString lease.expiresAtTick },
          { key := "status", val := lease.status.render }
        ] ++ gpuScrubFields rp' lease.resource
        return RpcResponse.success reqId {
          summary := s!"claimed mail #{mailId} -> lease #{lease.leaseId} ({lease.resource.render}) active for {lease.borrower}"
          fields
        } (persisted := true)

  | .sipStatus =>
    srv.state.atomically do
      let reg := (← get).convergence
      let nativeVerified := (reg.services.filter (·.stage == .nativeIxosdVerified)).length
      let compiled := (reg.services.filter (·.stage == .compiledIxsip)).length
      let hostLean := (reg.services.filter (·.stage == .hostLean)).length
      let items := reg.services.map fun s =>
        let digHex := match s.artifactDigest? with
          | some a => hexOfBytes a.hash
          | none   => "-"
        s!"sip|{s.serviceId}|{s.displayName}|{s.sourceKind}|{s.sourceTarget}|{s.entryConst}|{s.stage.render}|{s.artifactBytes}|{s.slabsFree}/{s.slabsTotal}|{s.verifiedRuns}|{digHex}|{s.lastLogSummary}"
      return RpcResponse.success reqId {
        summary := convergenceSummary reg
        fields := [
          { key := "total_services", val := toString reg.services.length },
          { key := "native_verified", val := toString nativeVerified },
          { key := "compiled_ixsip", val := toString compiled },
          { key := "host_lean", val := toString hostLean }
        ]
        items
      }

  | .sipRegister serviceId displayName sourceKind sourceTarget entryConst =>
    srv.state.atomically do
      let st ← get
      match registerService st.convergence actor serviceId displayName sourceKind sourceTarget entryConst with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (reg', entry) =>
        set { st with convergence := reg' }
        return RpcResponse.success reqId {
          summary := s!"registered self-hosting service '{entry.serviceId}' ({entry.sourceKind}: {entry.sourceTarget})"
          fields := [
            { key := "service_id", val := entry.serviceId },
            { key := "display_name", val := entry.displayName },
            { key := "source_kind", val := entry.sourceKind },
            { key := "source_target", val := entry.sourceTarget },
            { key := "entry_const", val := entry.entryConst },
            { key := "stage", val := entry.stage.render }
          ]
        } (persisted := true)

  | .sipVerify serviceId expectedMarker? =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized
        s!"actor '{actor.address}' is not authorized to verify or promote service '{serviceId}'"
    let (regSnap, svc?) ← srv.state.atomically do
      let reg := (← get).convergence
      pure (reg, findService? reg serviceId)
    let some svc := svc?
      | return RpcResponse.failure reqId .declarationNotFound s!"unknown convergence service '{serviceId}'"
    let receiptRes ←
      if svc.sourceKind == "lane-file" then
        match splitLaneTarget svc.sourceTarget with
        | some (lid, relPath) =>
          match ← srv.readLaneFile lid relPath with
          | .error e => pure (.error e)
          | .ok leanSrc =>
            let rand ← Unix.csprngHex 8
            let tmpDir := srv.toolchain.workDir / s!"sip-lane-{rand}"
            Unix.ensurePrivateDir tmpDir.toString
            let tmpFile := tmpDir / "Actor.lean"
            try
              IO.FS.writeFile tmpFile leanSrc
              let effRoot ←
                if ← (srv.repoRoot / "IxOS").pathExists then pure srv.repoRoot
                else pure ((← toolchainRepoRoot? srv.toolchain).getD srv.repoRoot)
              let effFe := if srv.toolchain.ixBinPath?.isSome then "ix" else "native"
              verifyLaneSipActor srv.toolchain tmpFile svc.entryConst expectedMarker? effRoot effFe
            finally
              cleanupWorkDir tmpDir
        | none =>
          let effRoot ← resolveServiceRepoRoot srv svc
          match ← verifyAndPromoteService regSnap actor srv.toolchain effRoot serviceId expectedMarker? with
          | .error e => pure (.error e)
          | .ok (_, _, r) => pure (.ok r)
      else
        let effRoot ← resolveServiceRepoRoot srv svc
        match ← verifyAndPromoteService regSnap actor srv.toolchain effRoot serviceId expectedMarker? with
        | .error e => pure (.error e)
        | .ok (_, _, r) => pure (.ok r)
    match receiptRes with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok receipt =>
      let commitRes ← srv.state.atomically do
        let st ← get
        match promoteVerifiedIxosd st.convergence actor serviceId receipt with
        | .error e => pure (Except.error e)
        | .ok (reg', rec') =>
          set { st with convergence := reg' }
          pure (Except.ok rec')
      match commitRes with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok rec' =>
        return RpcResponse.success reqId {
          summary := s!"verified & promoted '{rec'.serviceId}' -> {rec'.stage.render} ({rec'.slabsFree}/{rec'.slabsTotal} slabs, runs={rec'.verifiedRuns})"
          fields := [
            { key := "service_id", val := rec'.serviceId },
            { key := "stage", val := rec'.stage.render },
            { key := "artifact_bytes", val := toString rec'.artifactBytes },
            { key := "artifact_digest", val := hexOfBytes receipt.artifactDigest.hash },
            { key := "slabs_free", val := toString rec'.slabsFree },
            { key := "slabs_total", val := toString rec'.slabsTotal },
            { key := "verified_runs", val := toString rec'.verifiedRuns },
            { key := "log_summary", val := rec'.lastLogSummary }
          ]
          digest? := some receipt.artifactDigest
        } (persisted := true)

  | .milestoneStatus frontId? =>
    srv.state.atomically do
      let msStore := (← get).milestones
      let msList := match frontId? with
        | some fid => msStore.forFront fid
        | none     => msStore.milestones
      let syncedCount := (msList.filter (·.gitSynced)).length
      let items := msList.map fun m =>
        s!"ms|{m.milestoneId}|{m.frontId}|{m.epochSeq}|{m.declCount}|{m.cleanSpecsVerified}|{m.gitSynced}|{m.gitFsckOk}|{m.whirEnvelopeBytes.size}|{hexOfBytes m.claimDigest.hash}|{hexOfBytes m.whirEnvelopeAddr.hash}|{hexOfBytes m.nsCheckpointAddr.hash}|{m.gitNsCommitOid?.getD "-"}"
      return RpcResponse.success reqId {
        summary := s!"milestones={msList.length} latest_epoch={msStore.latestEpochSeq} git_synced={syncedCount}"
        fields := [
          { key := "milestone_count", val := toString msList.length },
          { key := "latest_epoch", val := toString msStore.latestEpochSeq },
          { key := "git_synced_count", val := toString syncedCount },
          { key := "zone_aid", val := hexOfBytes msStore.zoneAid.hash },
          { key := "notary_ready", val := toString msStore.notaryKeyReady }
        ]
        items
      }

  | .milestoneSeal frontId requireCleanSpecs =>
    match sealMilestoneAuth actor frontId with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok () => pure ()
    let snapRes ← srv.state.atomically do
      let st ← get
      match st.fronts.find? frontId with
      | none => pure (Except.error (.laneNotFound, s!"unknown front '{frontId}'"))
      | some fr => pure (Except.ok (fr.workspaceName, st.store, st.milestones, st.store.oplog.head?))
    let (wsName, storeSnap, msSnap, latestOp?) ← match snapRes with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok v => pure v
    let (commitId, preModuleAddr, preModuleBytes, unresolvedConflicts, checks) ←
      match auditWorkspaceForMilestone storeSnap wsName loaded? with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok v => pure v
    match ← sealMilestoneWithPqNotary srv.homeDir msSnap actor frontId commitId preModuleAddr
        unresolvedConflicts checks requireCleanSpecs with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok (msStore', rec_) =>
      let commitOk ← srv.state.atomically do
        let st ← get
        if st.milestones.latestEpochSeq != msSnap.latestEpochSeq then
          pure false
        else
          set { st with
            milestones := msStore'
            milestoneArtifacts := st.milestoneArtifacts.insert rec_.milestoneId (preModuleBytes, latestOp?)
          }
          pure true
      unless commitOk do
        return RpcResponse.failure reqId .staleSource
          s!"milestone epoch advanced concurrently while sealing front '{frontId}'"
      return RpcResponse.success reqId {
        summary := s!"sealed milestone #{rec_.milestoneId} on front '{rec_.frontId}' (epoch={rec_.epochSeq}, decls={rec_.declCount}, whir={rec_.whirEnvelopeBytes.size}B, clean={rec_.cleanSpecsVerified})"
        fields := [
          { key := "milestone_id", val := toString rec_.milestoneId },
          { key := "front", val := rec_.frontId },
          { key := "epoch_seq", val := toString rec_.epochSeq },
          { key := "decl_count", val := toString rec_.declCount },
          { key := "clean_specs_verified", val := toString rec_.cleanSpecsVerified },
          { key := "claim_digest", val := hexOfBytes rec_.claimDigest.hash },
          { key := "host_receipt_bytes", val := toString rec_.hostReceiptBytes.size },
          { key := "whir_envelope_bytes", val := toString rec_.whirEnvelopeBytes.size },
          { key := "whir_envelope_addr", val := hexOfBytes rec_.whirEnvelopeAddr.hash },
          { key := "ns_checkpoint_addr", val := hexOfBytes rec_.nsCheckpointAddr.hash }
        ]
        digest? := some rec_.claimDigest
      } (persisted := true)

  | .milestoneSync milestoneId gitDir? includeBuildCache =>
    unless actor.isOwner do
      return RpcResponse.failure reqId .unauthorized "only server owner may sync milestones to Git"
    match validateOptionalGitDir gitDir? with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok () => pure ()
    let lookupRes ← srv.state.atomically do
      let st ← get
      match st.milestones.find? milestoneId with
      | none => pure (Except.error (.declarationNotFound, s!"unknown milestone #{milestoneId}"))
      | some ms =>
        match st.milestoneArtifacts[milestoneId]? with
        | some (preBytes, op?) => pure (Except.ok (ms, preBytes, op?))
        | none =>
          match exportCommitModule st.store ms.commitId with
          | .error se => pure (Except.error (.internalError, storeErrorMsg se))
          | .ok preMod =>
            let sorted : PreModule := { preMod with decls := topoSortPreDecls preMod.decls }
            pure (Except.ok (ms, encodePreModule sorted, st.store.oplog.head?))
    let (ms, preModuleBytes, opEntry?) ← match lookupRes with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok v => pure v
    let (gitDir, v10Dir) := resolveMilestoneSyncPaths srv.homeDir gitDir? ms.gitRepoPath?
    let cacheSample? ←
      if includeBuildCache then
        some <$> findOrSynthBuildCacheSample srv.toolchain.cacheDir ms
      else
        pure none
    match ← syncMilestoneToGit gitDir v10Dir ms preModuleBytes opEntry? cacheSample? with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok receipt =>
      srv.state.atomically do
        let st ← get
        let ms' := st.milestones.recordGitSync milestoneId receipt
        let cacheMap' := match receipt.cacheAddr? with
          | some ca => st.milestoneCacheAddrs.insert milestoneId ca
          | none    => st.milestoneCacheAddrs
        set { st with milestones := ms', milestoneCacheAddrs := cacheMap' }
      return RpcResponse.success reqId {
        summary := s!"synced milestone #{milestoneId} to Git ({receipt.objectFormat}/{receipt.refFormat}, fsck={receipt.fsckOk}, whir_inlined={receipt.whirEnvelopeInlined})"
        fields := [
          { key := "milestone_id", val := toString milestoneId },
          { key := "git_repo", val := receipt.gitRepoPath },
          { key := "ns_commit_oid", val := receipt.nsCommitOid },
          { key := "rev_commit_oid", val := receipt.revCommitOid },
          { key := "op_commit_oid", val := receipt.opCommitOid?.getD "" },
          { key := "cache_pointer_bytes", val := match receipt.cachePointerBytes? with | some n => toString n | none => "0" },
          { key := "cache_addr", val := match receipt.cacheAddr? with | some a => hexOfBytes a.hash | none => "" },
          { key := "fsck_ok", val := toString receipt.fsckOk },
          { key := "object_format", val := receipt.objectFormat },
          { key := "ref_format", val := receipt.refFormat },
          { key := "whir_inlined", val := toString receipt.whirEnvelopeInlined }
        ]
        digest? := some receipt.whirEnvelopeAddr
      } (persisted := true)

  | .milestoneVerify milestoneId gitDir? =>
    match validateOptionalGitDir gitDir? with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok () => pure ()
    let lookupRes ← srv.state.atomically do
      let st ← get
      match st.milestones.find? milestoneId with
      | none => pure (Except.error (.declarationNotFound, s!"unknown milestone #{milestoneId}"))
      | some ms =>
        pure (Except.ok (ms, st.milestones.notaryPubKey?, st.milestoneCacheAddrs[milestoneId]?))
    let (ms, notaryPubKey?, expectedCacheAddr?) ← match lookupRes with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok v => pure v
    if !actor.isOwner then
      if let some g := gitDir? then
        if ms.gitRepoPath? != some g then
          return RpcResponse.failure reqId .unauthorized
            "only server owner may override gitDir during milestone verification"
    let (gitDir, v10Dir) := resolveMilestoneSyncPaths srv.homeDir gitDir? ms.gitRepoPath?
    match ← verifyGitMilestoneSync gitDir v10Dir ms.epochSeq ms.whirEnvelopeAddr
        expectedCacheAddr? notaryPubKey? with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok rep =>
      return RpcResponse.success reqId {
        summary := s!"verified Git milestone #{milestoneId} (epoch={rep.epochSeq}, fsck={rep.fsckOk}, pq_sig={rep.pqSigVerified}, whir={rep.whirHeaderValid}, cache_hydrated={rep.cacheHydrated})"
        fields := [
          { key := "milestone_id", val := toString milestoneId },
          { key := "epoch_seq", val := toString rep.epochSeq },
          { key := "fsck_ok", val := toString rep.fsckOk },
          { key := "pq_sig_verified", val := toString rep.pqSigVerified },
          { key := "whir_verified", val := toString rep.whirHeaderValid },
          { key := "whir_inlined", val := toString rep.whirInlined },
          { key := "cache_hydrated", val := toString rep.cacheHydrated },
          { key := "ns_commit_oid", val := ms.gitNsCommitOid?.getD "" },
          { key := "rev_commit_oid", val := ms.gitRevCommitOid?.getD "" },
          { key := "git_repo", val := rep.gitRepoPath },
          { key := "ns_checkpoint_addr", val := hexOfBytes rep.nsCheckpointAddr.hash },
          { key := "whir_envelope_addr", val := hexOfBytes rep.whirEnvelopeAddr.hash },
          { key := "cache_addr", val := match rep.cacheAddr? with | some a => hexOfBytes a.hash | none => "" }
        ]
        digest? := some rep.nsCheckpointAddr
      }

  | .dogfoodImport laneId repoRelPath destRelPath =>
    match ← readRepoSourceForDogfood srv.repoRoot repoRelPath with
    | .error (c, m) => return RpcResponse.failure reqId c m
    | .ok contents =>
      match ← srv.writeLaneFileCas laneId destRelPath contents none with
      | .error (c, m) => return RpcResponse.failure reqId c m
      | .ok (.stale _) =>
        return RpcResponse.failure reqId .staleSource
          s!"lane file '{destRelPath}' changed concurrently during dogfoodImport"
      | .ok .written =>
        let digest := Address.b2m16Pure contents.toUTF8
        return RpcResponse.success reqId {
          summary := s!"imported '{repoRelPath}' -> lane '{laneId}:{destRelPath}' ({contents.toUTF8.size} B)"
          fields := [
            { key := "lane", val := laneId },
            { key := "source_path", val := repoRelPath },
            { key := "dest_path", val := destRelPath },
            { key := "bytes", val := toString contents.toUTF8.size },
            { key := "digest", val := hexOfBytes digest.hash }
          ]
          digest? := some digest
        } (persisted := true)

/-- In-process binary `IxON v6` frame dispatcher (`ByteArray → IO ByteArray`).
    **P0-1 Security Invariant:** ALWAYS dispatches with `trustedInProcessOwner := false` so
    decoded wire frames lacking `authToken?` fail closed with `.unauthorized`! -/
def dispatchFrame (srv : ServerHandle) (reqBytes : ByteArray)
    (cancel? : Option CancelToken := none) : IO ByteArray := do
  match RpcRequest.decode reqBytes with
  | .error e =>
    return (RpcResponse.failure 0 .usageError s!"malformed IxON v6 RPC frame: {e}").encode
  | .ok req =>
    let resp ← srv.dispatch req cancel? (trustedInProcessOwner := false)
    return resp.encode

/-! ## Section 4: Bounded Concurrent `0o600` Unix-Socket Transport Loop & Client Helper -/

private def pruneFinishedTasks (tasks : Array (Task (Except IO.Error Unit))) :
    IO (Array (Task (Except IO.Error Unit))) := do
  let mut live : Array (Task (Except IO.Error Unit)) := #[]
  for t in tasks do
    if !(← IO.hasFinished t) then
      live := live.push t
  pure live

/-- Serve bounded concurrent binary length-framed `IxON v6` RPC requests on a `0o600` `AF_UNIX`
    socket inside a verified `0700` owner-only parent directory (`P1-1`, `P1-2`, `P2-10`).
    Uses a `Std.Semaphore` to cap concurrent handler tasks to `maxConcurrent` (default 16)
    WITHOUT head-of-line blocking on `activeTasks[0]`, continuously prunes completed `Task`
    handles, and loops unbounded when `maxRequests? = none`. -/
def serveUnixSocket (srv : ServerHandle) (socketPath : System.FilePath)
    (maxRequests? : Option Nat := none) (maxConcurrent : Nat := 16) : IO Unit := do
  if let some parent := socketPath.parent then
    if let some grandParent := parent.parent then
      IO.FS.createDirAll grandParent
  let cap := max 1 maxConcurrent
  let listenFd ← Unix.listen socketPath.toString
  let sem ← Std.Semaphore.new cap
  let mut activeTasks : Array (Task (Except IO.Error Unit)) := #[]
  let mut served : Nat := 0
  try
    while (match maxRequests? with | some lim => decide (served < lim) | none => true) do
      -- P2-10: Acquire semaphore permit (wakes immediately as soon as ANY handler finishes!)
      let permit ← sem.acquire
      let _ ← IO.wait permit.result?
      activeTasks ← pruneFinishedTasks activeTasks
      let clientFd ← try
          Unix.accept listenFd
        catch e =>
          sem.release
          throw e
      let t ← IO.asTask (prio := .dedicated) do
        try
          let reqBytes ← Unix.readFrame clientFd
          let respBytes ← srv.dispatchFrame reqBytes
          Unix.writeFrame clientFd respBytes
        finally
          Unix.close clientFd
          sem.release
      activeTasks := activeTasks.push t
      served := served + 1
    for t in activeTasks do
      let _ ← IO.wait t
  finally
    Unix.close listenFd
    try IO.FS.removeFile socketPath catch _ => pure ()

private def rpcClientTimeoutMs? : RpcOp → Option UInt32
  | .sipVerify _ _ => some 180000
  | .devCompile _ _ _ _ _ => some 180000
  | .devTest _ _ _ _ _ _ _ => some 180000
  | .milestoneSeal _ _ => some 180000
  | .milestoneSync _ _ _ => some 180000
  | .milestoneVerify _ _ => some 180000
  | _ => none

/-- Client helper: send one typed `RpcRequest` over a `0o600` `AF_UNIX` socket and decode
    the binary `IxON v6` `RpcResponse`. -/
def callUnixRpc (socketPath : System.FilePath) (req : RpcRequest) :
    IO (Except String RpcResponse) := do
  let respBytes ← Unix.callSocket socketPath.toString req.encode Unix.defaultMaxFrameBytes
    (rpcClientTimeoutMs? req.op)
  pure (RpcResponse.decode respBytes)

end ServerHandle

end IxDE.Server.Dispatcher
