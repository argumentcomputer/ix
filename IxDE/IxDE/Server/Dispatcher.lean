import Std.Sync.Mutex
import Std.Sync.Semaphore
import IxDE.Elab
import IxDE.Server.Unix
import IxDE.Server.Safety
import IxDE.Server.Journal
import IxDE.Server.Proto
import IxDE.Server.Goals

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

/-! ## Section 1: Server State & Initialization -/

structure ServerInner where
  lanes           : Std.HashMap String LaneRecord := {}
  submittingLanes : Std.HashSet String := {}
  tokens          : TokenStore
  goals           : GoalStore := GoalStore.empty
  inbox           : InboxStore := InboxStore.empty
  defaultEnv?     : Option FrozenImportBase := none

structure ServerHandle where
  repoRoot        : System.FilePath
  homeDir         : System.FilePath
  state           : Std.Mutex ServerInner
  warmCache       : WarmEnvCache
  proveSession    : WarmProveSession
  startupRecovery : Array RecoveryAction := #[]

namespace ServerHandle

/-- Initialize an `ixde-server` bound to `repoRoot` with home directory `homeDir?` (default `<repo>/.ixde`).
    Immediately runs `Journal.recoverPendingJournals` on startup so incomplete pre-mutation journals
    are cleanly discarded and complete crashed journals are rolled back before serving requests! -/
def init (repoRoot : System.FilePath) (homeDir? : Option System.FilePath := none)
    (adminToken? : Option String := none) : IO (Except String ServerHandle) := do
  let realRepo ← try IO.FS.realPath repoRoot catch e =>
    return .error s!"ixde-server: invalid repoRoot '{repoRoot}': {e}"
  let homeDir := homeDir?.getD (realRepo / ".ixde")
  if let some parent := homeDir.parent then
    IO.FS.createDirAll parent
  Unix.ensurePrivateDir homeDir.toString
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
  let stMutex ← Std.Mutex.new {
    lanes := {}
    submittingLanes := {}
    tokens := { adminToken := adminTok }
    goals := GoalStore.empty
    inbox := InboxStore.empty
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
  | _ => none

private def isStatusOnlyOp : RpcOp → Bool
  | .status _ => true
  | .ping => true
  | .help _ _ => true
  | _ => false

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
      set { st with lanes := lanes', tokens := tokens' }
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
      set { st with lanes := lanes', tokens := tokens' }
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
      set { st with tokens := tokens' }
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
              set { st with lanes := lanes', tokens := tokens' }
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

/-- Client helper: send one typed `RpcRequest` over a `0o600` `AF_UNIX` socket and decode
    the binary `IxON v6` `RpcResponse`. -/
def callUnixRpc (socketPath : System.FilePath) (req : RpcRequest) :
    IO (Except String RpcResponse) := do
  let respBytes ← Unix.callSocket socketPath.toString req.encode
  pure (RpcResponse.decode respBytes)

end ServerHandle

end IxDE.Server.Dispatcher
