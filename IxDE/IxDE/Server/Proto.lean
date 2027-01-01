import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.PreIxon.Core
import IxDE.IxonData

/-!
# `IxDE.Server.Proto` — Zero-JSON Binary Framed `IxON v6` RPC Protocol, Ergonomic `.ixon` Rendering & Single-Source `Help`

Implements the IxDE 0.7 §7.1 / §7.2 control-plane wire & CLI surface with **ZERO JSON**:
1. **Binary `IxON v6` Framed RPC (`EA 13` `rpcSwarm`):**
   - Header `[0xEA, 0x13, major, minor, subKind]` (`0x01` = `RpcRequest`, `0x02` = `RpcResponse`),
     validated fail-closed via `Ix.TagRegistry.peekHeader` (rejecting `0xFF.*` dev versions,
     wrong tags, truncation, and trailing bytes).
2. **Typed `RpcErrorCode` & Exact `0/1/2` CLI Exit-Code Mapping:**
   - `0`: success (`ok = true`)
   - `1`: operational / semantic / policy / elab / conflict / `LANE_CLOSED` refusal
   - `2`: usage / framing / wire / internal transport error
3. **Ergonomic `.ixon` CLI Rendering via `IxDE.IxonData`:**
   - Schema-typed `rpcSchemaEnv` (`IxDE.Rpc.Response`, `IxDE.Rpc.Error`, `IxDE.Rpc.Field`)
     allowing every CLI response to render cleanly as valid, parseable ergonomic `.ixon` text
     via `IxDE.IxonData.printDocument` (or raw binary `IxON v6` under `--format wire`).
4. **Single-Source `Help` Registry (`IxDE.Server.Proto.Help`):**
   - Auto-adapts global & per-command help for main-agent vs delegated-worker sessions
     (omitting `<lane>` and filtering non-worker commands in worker mode).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Proto

open IxDE.PreIxon
open IxDE.IxonData

/-! ## Section 1: Protocol Constants & Typed Error Codes (`0/1/2` Exit Mapping) -/

def RPC_API_VERSION : Nat := 1
def RPC_SUBKIND_REQUEST  : UInt8 := 0x01
def RPC_SUBKIND_RESPONSE : UInt8 := 0x02

/-- Typed RPC error codes covering `lane` + `origin/ap/multi-swarm` + IxDE 0.7 `VerifyElabV2`. -/
inductive RpcErrorCode where
  | usageError
  | invalidLaneId
  | laneNotFound
  | laneClosed
  | unauthorized
  | pathConfinementViolation
  | declarationNotFound
  | declarationAmbiguous
  | elabFailed
  | policyFailed
  | staleSource
  | journalError
  | goalError
  | cancelled
  | internalError
  deriving BEq, DecidableEq, Repr, Inhabited

namespace RpcErrorCode

def toU8 : RpcErrorCode → UInt8
  | .usageError               => 1
  | .invalidLaneId            => 2
  | .laneNotFound             => 3
  | .laneClosed               => 4
  | .unauthorized             => 5
  | .pathConfinementViolation => 6
  | .declarationNotFound      => 7
  | .declarationAmbiguous     => 8
  | .elabFailed               => 9
  | .policyFailed             => 10
  | .staleSource              => 11
  | .journalError             => 12
  | .goalError                => 13
  | .cancelled                => 14
  | .internalError            => 15

def ofU8? : UInt8 → Option RpcErrorCode
  | 1  => some .usageError
  | 2  => some .invalidLaneId
  | 3  => some .laneNotFound
  | 4  => some .laneClosed
  | 5  => some .unauthorized
  | 6  => some .pathConfinementViolation
  | 7  => some .declarationNotFound
  | 8  => some .declarationAmbiguous
  | 9  => some .elabFailed
  | 10 => some .policyFailed
  | 11 => some .staleSource
  | 12 => some .journalError
  | 13 => some .goalError
  | 14 => some .cancelled
  | 15 => some .internalError
  | _  => none

def codeString : RpcErrorCode → String
  | .usageError               => "USAGE_ERROR"
  | .invalidLaneId            => "INVALID_LANE_ID"
  | .laneNotFound             => "LANE_NOT_FOUND"
  | .laneClosed               => "LANE_CLOSED"
  | .unauthorized             => "UNAUTHORIZED"
  | .pathConfinementViolation => "PATH_CONFINEMENT_VIOLATION"
  | .declarationNotFound      => "DECLARATION_NOT_FOUND"
  | .declarationAmbiguous     => "DECLARATION_AMBIGUOUS"
  | .elabFailed               => "ELAB_FAILED"
  | .policyFailed             => "POLICY_FAILED"
  | .staleSource              => "STALE_SOURCE"
  | .journalError             => "JOURNAL_ERROR"
  | .goalError                => "GOAL_ERROR"
  | .cancelled                => "CANCELLED"
  | .internalError            => "INTERNAL_ERROR"

/-- Exact `0/1/2` CLI exit-code mapping:
    - `2` for CLI usage / malformed wire / internal transport errors
    - `1` for semantic / policy / elab / authorization / `LANE_CLOSED` refusals. -/
def cliExitCode : RpcErrorCode → UInt8
  | .usageError    => 2
  | .internalError => 2
  | _              => 1

end RpcErrorCode

structure RpcError where
  code    : RpcErrorCode
  message : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Section 2: Typed `RpcOp`, `RpcRequest`, `RpcPayload`, & `RpcResponse` -/

/-- Typed RPC operations handled by `ixde-server` (Gate G2). -/
inductive RpcOp where
  | ping
  | status (laneId : String)
  | newLane (laneId : String)
  | forkLane (parentLaneId childLaneId : String)
  | finishLane (laneId : String)
  | discardLane (laneId : String)
  | listLanes
  | delegate (laneId participant agent : String)
  | revoke (laneId : String)
  | help (workerMode : Bool) (command? : Option String)
  | readFile (laneId relPath : String)
  | writeFile (laneId relPath contents : String) (expected? : Option String)
  | elabSource (moduleName src : String) (emitTier1 : Bool)
  | elabPreIxon (moduleName : String) (preIxonWire : ByteArray) (emitTier1 : Bool)
  | warmEnvStats
  | declarations (laneId relPath : String)
  | showDecl (laneId relPath query : String)
  | contextDecl (laneId relPath query : String)
  | goals (laneId relPath query : String)
  | prove (laneId relPath query proofBody : String) (checkOnly : Bool)
  | proveSessionStep (laneId : String) (reqBytes : ByteArray)
  | extractSorry (laneId relPath query helperName : String) (checkOnly : Bool)
  | extractGoal (laneId relPath query helperName : String) (checkOnly : Bool)
  | extractHave (laneId relPath query haveName helperName : String) (checkOnly : Bool)
  | nearestSorries (laneId relPath query : String)
  | verify (laneId relPath query : String) (noSorry noNewAxioms noUnsafe affected : Bool)
           (expectedType? : Option String)
  | goalCreate (description : String) (parentId? : Option String)
               (file? decl? expectedType? assignee? : Option String) (noSorry : Bool)
  | goalSplit (parentId : String) (childDescriptions : List String)
  | goalRevise (goalId : String) (expectedRev : Nat) (description? : Option String)
               (assignee? laneId? : Option String)
  | goalAccept (goalId laneId : String)
  | goalList
  | inboxSend (recipient kind body : String) (goalId? laneId? dedupKey? : Option String)
  | inboxRead (address? : Option String) (after? : Option Nat) (limit : Nat)
  | inboxAck (address? : Option String) (cursor : Nat)
  | submitLane (laneId : String)
  | recoverJournals
  -- Phase 1 Multi-Agent Fronts, Shared PreIxon IxStore, & ixcc-dev / ixosd Build+Test Loop
  | frontCreate (frontId owner goal : String) (parentFront? : Option String)
  | frontList
  | frontStatus (frontId : String)
  | frontAgentRegister (frontId agentName participant task : String)
  | frontAgentUpdate (frontId agentName status activity : String)
  | frontMergeAgent (frontId agentName : String)
  | storePutDecl (workspace sExpr desc : String)
  | storeListDecls (workspace : String)
  | storeDiff (leftWs rightWs : String)
  | storeUndo (workspace : String)
  | storeResolveConflict (workspace sExpr : String)
  | devCompile (targetKind target rootConst mode frontend : String)
  | devTest (targetKind target rootConst mode frontend : String)
            (runArgs : List String) (expected? : Option String)
  -- Phase 2 Owner-Approved Teammate<->Agent Interaction & WYSIWYS Ixsy Spec Audit
  | frontSetPolicy (frontId policy : String)
  | frontAskAgent (frontId agentName kind body : String)
  | frontApprovals (frontId? : Option String) (pendingOnly : Bool)
  | frontDecideApproval (interactionId : Nat) (approve : Bool) (note : String)
  | specAudit (workspace declName : String)
  | frontDashboard
  -- Phase 3 Unique Resource Capabilities, Revocable Leases & Capability Mail
  | capStatus
  | capInit (numCores hkCount numGpus : Nat)
  | capCoreSplit (tokId subMask : Nat)
  | capCoreMerge (idA idB : Nat)
  | capBenchActivate (exclusiveCoreMask : Nat)
  | capBenchDeactivate
  | capGpuCheck (gpuId : Nat)
  | capLeaseMint (borrower resource : String) (ttl : Nat)
  | capLeaseReturn (leaseId : Nat)
  | capLeaseRevoke (leaseId : Nat) (reason : String)
  | capTick (delta : Nat)
  | capReclaimAgent (agentAddr : String)
  | capMailRequest (toAddr resource : String) (ttl : Nat) (reason : String)
  | capMailOffer (borrower resource : String) (ttl : Nat)
  | capMailRead (addr? : Option String) (unreadOnly : Bool)
  | capMailClaim (mailId : Nat)
  -- Phase 4 Self-Hosting Convergence, Certified Milestones, PQ IxNS & 3B Git-Diet Sync
  | sipStatus
  | sipRegister (serviceId displayName sourceKind sourceTarget entryConst : String)
  | sipVerify (serviceId : String) (expectedMarker? : Option String)
  | milestoneStatus (frontId? : Option String)
  | milestoneSeal (frontId : String) (requireCleanSpecs : Bool)
  | milestoneSync (milestoneId : Nat) (gitDir? : Option String) (includeBuildCache : Bool)
  | milestoneVerify (milestoneId : Nat) (gitDir? : Option String)
  | dogfoodImport (laneId repoRelPath destRelPath : String)
  deriving BEq, Repr, Inhabited

/-- Canonical binary `IxON v6` RPC request envelope (`EA 13 00 06 01`). -/
structure RpcRequest where
  apiVersion : Nat := RPC_API_VERSION
  requestId  : Nat := 1
  authToken? : Option String := none
  op         : RpcOp
  deriving BEq, Repr, Inhabited

/-- Typed structured payload returned inside `RpcResponse` (ZERO JSON!). -/
structure RpcField where
  key : String
  val : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure RpcPayload where
  summary   : String := ""
  fields    : List RpcField := []
  items     : List String := []
  digest?   : Option Address := none
  rawBytes? : Option ByteArray := none
  deriving BEq, Repr, Inhabited

/-- Canonical binary `IxON v6` RPC response envelope (`EA 13 00 06 02`). -/
structure RpcResponse where
  apiVersion : Nat := RPC_API_VERSION
  requestId  : Nat := 1
  ok         : Bool
  persisted  : Bool := false
  payload    : RpcPayload := {}
  error?     : Option RpcError := none
  deriving BEq, Repr, Inhabited

namespace RpcResponse

/-- Exact `0/1/2` CLI exit code derived purely from `RpcResponse`. -/
def cliExitCode (r : RpcResponse) : UInt8 :=
  if r.ok then 0
  else match r.error? with
    | some e => e.code.cliExitCode
    | none   => 1

def success (reqId : Nat) (payload : RpcPayload := {}) (persisted : Bool := false) : RpcResponse :=
  { apiVersion := RPC_API_VERSION, requestId := reqId, ok := true, persisted, payload, error? := none }

def failure (reqId : Nat) (code : RpcErrorCode) (message : String)
    (payload : RpcPayload := {}) : RpcResponse :=
  { apiVersion := RPC_API_VERSION, requestId := reqId, ok := false, persisted := false,
    payload, error? := some { code, message } }

end RpcResponse

/-! ## Section 3: Canonical Binary `EA 13` Wire Codec (`RpcRequest` / `RpcResponse`, ZERO JSON!) -/

private def encBoolP (b : Bool) : List UInt8 := [if b then 1 else 0]
private def decBoolP : List UInt8 → Option (Bool × List UInt8)
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

private def encBytesP (bs : ByteArray) : List UInt8 :=
  encNat bs.size ++ bs.data.toList

private def decBytesP (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decNat bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len r1 [] with
    | none => none
    | some (raw, r2) => some (ByteArray.mk raw.toArray, r2)

private def encRpcOp : RpcOp → List UInt8
  | .ping => [0]
  | .status lid => 1 :: encString lid
  | .newLane lid => 2 :: encString lid
  | .forkLane p c => 3 :: (encString p ++ encString c)
  | .finishLane lid => 4 :: encString lid
  | .discardLane lid => 5 :: encString lid
  | .listLanes => [6]
  | .delegate lid p a => 7 :: (encString lid ++ encString p ++ encString a)
  | .revoke lid => 8 :: encString lid
  | .help w c? => 9 :: (encBoolP w ++ encOpt encString c?)
  | .readFile lid p => 10 :: (encString lid ++ encString p)
  | .writeFile lid p c exp? => 11 :: (encString lid ++ encString p ++ encString c ++ encOpt encString exp?)
  | .elabSource m s t1 => 12 :: (encString m ++ encString s ++ encBoolP t1)
  | .elabPreIxon m w t1 => 13 :: (encString m ++ encBytesP w ++ encBoolP t1)
  | .warmEnvStats => [14]
  | .declarations lid p => 15 :: (encString lid ++ encString p)
  | .showDecl lid p q => 16 :: (encString lid ++ encString p ++ encString q)
  | .contextDecl lid p q => 17 :: (encString lid ++ encString p ++ encString q)
  | .goals lid p q => 18 :: (encString lid ++ encString p ++ encString q)
  | .prove lid p q b co => 19 :: (encString lid ++ encString p ++ encString q ++ encString b ++ encBoolP co)
  | .proveSessionStep lid bs => 20 :: (encString lid ++ encBytesP bs)
  | .extractSorry lid p q h co => 21 :: (encString lid ++ encString p ++ encString q ++ encString h ++ encBoolP co)
  | .extractGoal lid p q h co => 22 :: (encString lid ++ encString p ++ encString q ++ encString h ++ encBoolP co)
  | .extractHave lid p q hn h co => 23 :: (encString lid ++ encString p ++ encString q ++ encString hn ++ encString h ++ encBoolP co)
  | .nearestSorries lid p q => 24 :: (encString lid ++ encString p ++ encString q)
  | .verify lid p q ns na nu af et? =>
    25 :: (encString lid ++ encString p ++ encString q ++
      encBoolP ns ++ encBoolP na ++ encBoolP nu ++ encBoolP af ++ encOpt encString et?)
  | .goalCreate desc par? f? d? et? asg? ns =>
    26 :: (encString desc ++ encOpt encString par? ++ encOpt encString f? ++
      encOpt encString d? ++ encOpt encString et? ++ encOpt encString asg? ++ encBoolP ns)
  | .goalSplit par cs => 27 :: (encString par ++ encList encString cs)
  | .goalRevise gid rev d? asg? lid? =>
    28 :: (encString gid ++ encNat rev ++ encOpt encString d? ++ encOpt encString asg? ++ encOpt encString lid?)
  | .goalAccept gid lid => 29 :: (encString gid ++ encString lid)
  | .goalList => [30]
  | .inboxSend recp k b g? l? dk? =>
    31 :: (encString recp ++ encString k ++ encString b ++
      encOpt encString g? ++ encOpt encString l? ++ encOpt encString dk?)
  | .inboxRead addr? after? lim =>
    32 :: (encOpt encString addr? ++ encOpt encNat after? ++ encNat lim)
  | .inboxAck addr? cur => 33 :: (encOpt encString addr? ++ encNat cur)
  | .submitLane lid => 34 :: encString lid
  | .recoverJournals => [35]
  | .frontCreate fid own goal par? =>
    36 :: (encString fid ++ encString own ++ encString goal ++ encOpt encString par?)
  | .frontList => [37]
  | .frontStatus fid => 38 :: encString fid
  | .frontAgentRegister fid ag part task =>
    39 :: (encString fid ++ encString ag ++ encString part ++ encString task)
  | .frontAgentUpdate fid ag st act =>
    40 :: (encString fid ++ encString ag ++ encString st ++ encString act)
  | .frontMergeAgent fid ag =>
    41 :: (encString fid ++ encString ag)
  | .storePutDecl ws sx desc =>
    42 :: (encString ws ++ encString sx ++ encString desc)
  | .storeListDecls ws => 43 :: encString ws
  | .storeDiff lws rws => 44 :: (encString lws ++ encString rws)
  | .storeUndo ws => 45 :: encString ws
  | .storeResolveConflict ws sx => 46 :: (encString ws ++ encString sx)
  | .devCompile tk tgt root mode fe =>
    47 :: (encString tk ++ encString tgt ++ encString root ++ encString mode ++ encString fe)
  | .devTest tk tgt root mode fe args exp? =>
    48 :: (encString tk ++ encString tgt ++ encString root ++ encString mode ++ encString fe ++
           encList encString args ++ encOpt encString exp?)
  | .frontSetPolicy fid pol => 49 :: (encString fid ++ encString pol)
  | .frontAskAgent fid ag k body => 50 :: (encString fid ++ encString ag ++ encString k ++ encString body)
  | .frontApprovals fid? po => 51 :: (encOpt encString fid? ++ encBoolP po)
  | .frontDecideApproval iid app note => 52 :: (encNat iid ++ encBoolP app ++ encString note)
  | .specAudit ws decl => 53 :: (encString ws ++ encString decl)
  | .frontDashboard => [54]
  | .capStatus => [55]
  | .capInit nc hk ng => 56 :: (encNat nc ++ encNat hk ++ encNat ng)
  | .capCoreSplit tid mask => 57 :: (encNat tid ++ encNat mask)
  | .capCoreMerge idA idB => 58 :: (encNat idA ++ encNat idB)
  | .capBenchActivate mask => 59 :: encNat mask
  | .capBenchDeactivate => [60]
  | .capGpuCheck gid => 61 :: encNat gid
  | .capLeaseMint bor res ttl => 62 :: (encString bor ++ encString res ++ encNat ttl)
  | .capLeaseReturn lid => 63 :: encNat lid
  | .capLeaseRevoke lid reason => 64 :: (encNat lid ++ encString reason)
  | .capTick delta => 65 :: encNat delta
  | .capReclaimAgent addr => 66 :: encString addr
  | .capMailRequest toAddr res ttl reason =>
    67 :: (encString toAddr ++ encString res ++ encNat ttl ++ encString reason)
  | .capMailOffer bor res ttl => 68 :: (encString bor ++ encString res ++ encNat ttl)
  | .capMailRead addr? uo => 69 :: (encOpt encString addr? ++ encBoolP uo)
  | .capMailClaim mid => 70 :: encNat mid
  | .sipStatus => [71]
  | .sipRegister sid dname sk stgt ec =>
    72 :: (encString sid ++ encString dname ++ encString sk ++ encString stgt ++ encString ec)
  | .sipVerify sid exp? =>
    73 :: (encString sid ++ encOpt encString exp?)
  | .milestoneStatus fid? =>
    74 :: encOpt encString fid?
  | .milestoneSeal fid rcs =>
    75 :: (encString fid ++ encBoolP rcs)
  | .milestoneSync mid gdir? inc =>
    76 :: (encNat mid ++ encOpt encString gdir? ++ encBoolP inc)
  | .milestoneVerify mid gdir? =>
    77 :: (encNat mid ++ encOpt encString gdir?)
  | .dogfoodImport lid rp dp =>
    78 :: (encString lid ++ encString rp ++ encString dp)

private def decRpcOp : List UInt8 → Option (RpcOp × List UInt8)
  | 0 :: r => some (.ping, r)
  | 1 :: r => do let (lid, r1) ← decString r; pure (.status lid, r1)
  | 2 :: r => do let (lid, r1) ← decString r; pure (.newLane lid, r1)
  | 3 :: r => do let (p, r1) ← decString r; let (c, r2) ← decString r1; pure (.forkLane p c, r2)
  | 4 :: r => do let (lid, r1) ← decString r; pure (.finishLane lid, r1)
  | 5 :: r => do let (lid, r1) ← decString r; pure (.discardLane lid, r1)
  | 6 :: r => some (.listLanes, r)
  | 7 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (a, r3) ← decString r2
    pure (.delegate lid p a, r3)
  | 8 :: r => do let (lid, r1) ← decString r; pure (.revoke lid, r1)
  | 9 :: r => do let (w, r1) ← decBoolP r; let (c?, r2) ← decOpt decString r1; pure (.help w c?, r2)
  | 10 :: r => do let (lid, r1) ← decString r; let (p, r2) ← decString r1; pure (.readFile lid p, r2)
  | 11 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1
    let (c, r3) ← decString r2; let (exp?, r4) ← decOpt decString r3
    pure (.writeFile lid p c exp?, r4)
  | 12 :: r => do
    let (m, r1) ← decString r; let (s, r2) ← decString r1; let (t1, r3) ← decBoolP r2
    pure (.elabSource m s t1, r3)
  | 13 :: r => do
    let (m, r1) ← decString r; let (w, r2) ← decBytesP r1; let (t1, r3) ← decBoolP r2
    pure (.elabPreIxon m w t1, r3)
  | 14 :: r => some (.warmEnvStats, r)
  | 15 :: r => do let (lid, r1) ← decString r; let (p, r2) ← decString r1; pure (.declarations lid p, r2)
  | 16 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    pure (.showDecl lid p q, r3)
  | 17 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    pure (.contextDecl lid p q, r3)
  | 18 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    pure (.goals lid p q, r3)
  | 19 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    let (b, r4) ← decString r3; let (co, r5) ← decBoolP r4
    pure (.prove lid p q b co, r5)
  | 20 :: r => do
    let (lid, r1) ← decString r; let (bs, r2) ← decBytesP r1
    pure (.proveSessionStep lid bs, r2)
  | 21 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    let (h, r4) ← decString r3; let (co, r5) ← decBoolP r4
    pure (.extractSorry lid p q h co, r5)
  | 22 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    let (h, r4) ← decString r3; let (co, r5) ← decBoolP r4
    pure (.extractGoal lid p q h co, r5)
  | 23 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    let (hn, r4) ← decString r3; let (h, r5) ← decString r4; let (co, r6) ← decBoolP r5
    pure (.extractHave lid p q hn h co, r6)
  | 24 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    pure (.nearestSorries lid p q, r3)
  | 25 :: r => do
    let (lid, r1) ← decString r; let (p, r2) ← decString r1; let (q, r3) ← decString r2
    let (ns, r4) ← decBoolP r3; let (na, r5) ← decBoolP r4
    let (nu, r6) ← decBoolP r5; let (af, r7) ← decBoolP r6
    let (et?, r8) ← decOpt decString r7
    pure (.verify lid p q ns na nu af et?, r8)
  | 26 :: r => do
    let (desc, r1) ← decString r; let (par?, r2) ← decOpt decString r1
    let (f?, r3) ← decOpt decString r2; let (d?, r4) ← decOpt decString r3
    let (et?, r5) ← decOpt decString r4; let (asg?, r6) ← decOpt decString r5
    let (ns, r7) ← decBoolP r6
    pure (.goalCreate desc par? f? d? et? asg? ns, r7)
  | 27 :: r => do
    let (par, r1) ← decString r; let (cs, r2) ← decList decString r1
    pure (.goalSplit par cs, r2)
  | 28 :: r => do
    let (gid, r1) ← decString r; let (rev, r2) ← decNat r1
    let (d?, r3) ← decOpt decString r2; let (asg?, r4) ← decOpt decString r3
    let (lid?, r5) ← decOpt decString r4
    pure (.goalRevise gid rev d? asg? lid?, r5)
  | 29 :: r => do let (gid, r1) ← decString r; let (lid, r2) ← decString r1; pure (.goalAccept gid lid, r2)
  | 30 :: r => some (.goalList, r)
  | 31 :: r => do
    let (recp, r1) ← decString r; let (k, r2) ← decString r1; let (b, r3) ← decString r2
    let (g?, r4) ← decOpt decString r3; let (l?, r5) ← decOpt decString r4
    let (dk?, r6) ← decOpt decString r5
    pure (.inboxSend recp k b g? l? dk?, r6)
  | 32 :: r => do
    let (addr?, r1) ← decOpt decString r; let (after?, r2) ← decOpt decNat r1
    let (lim, r3) ← decNat r2
    pure (.inboxRead addr? after? lim, r3)
  | 33 :: r => do
    let (addr?, r1) ← decOpt decString r; let (cur, r2) ← decNat r1
    pure (.inboxAck addr? cur, r2)
  | 34 :: r => do let (lid, r1) ← decString r; pure (.submitLane lid, r1)
  | 35 :: r => some (.recoverJournals, r)
  | 36 :: r => do
    let (fid, r1) ← decString r; let (own, r2) ← decString r1
    let (goal, r3) ← decString r2; let (par?, r4) ← decOpt decString r3
    pure (.frontCreate fid own goal par?, r4)
  | 37 :: r => some (.frontList, r)
  | 38 :: r => do let (fid, r1) ← decString r; pure (.frontStatus fid, r1)
  | 39 :: r => do
    let (fid, r1) ← decString r; let (ag, r2) ← decString r1
    let (part, r3) ← decString r2; let (task, r4) ← decString r3
    pure (.frontAgentRegister fid ag part task, r4)
  | 40 :: r => do
    let (fid, r1) ← decString r; let (ag, r2) ← decString r1
    let (st, r3) ← decString r2; let (act, r4) ← decString r3
    pure (.frontAgentUpdate fid ag st act, r4)
  | 41 :: r => do
    let (fid, r1) ← decString r; let (ag, r2) ← decString r1
    pure (.frontMergeAgent fid ag, r2)
  | 42 :: r => do
    let (ws, r1) ← decString r; let (sx, r2) ← decString r1; let (desc, r3) ← decString r2
    pure (.storePutDecl ws sx desc, r3)
  | 43 :: r => do let (ws, r1) ← decString r; pure (.storeListDecls ws, r1)
  | 44 :: r => do let (lws, r1) ← decString r; let (rws, r2) ← decString r1; pure (.storeDiff lws rws, r2)
  | 45 :: r => do let (ws, r1) ← decString r; pure (.storeUndo ws, r1)
  | 46 :: r => do let (ws, r1) ← decString r; let (sx, r2) ← decString r1; pure (.storeResolveConflict ws sx, r2)
  | 47 :: r => do
    let (tk, r1) ← decString r; let (tgt, r2) ← decString r1; let (root, r3) ← decString r2
    let (mode, r4) ← decString r3; let (fe, r5) ← decString r4
    pure (.devCompile tk tgt root mode fe, r5)
  | 48 :: r => do
    let (tk, r1) ← decString r; let (tgt, r2) ← decString r1; let (root, r3) ← decString r2
    let (mode, r4) ← decString r3; let (fe, r5) ← decString r4
    let (args, r6) ← decList decString r5; let (exp?, r7) ← decOpt decString r6
    pure (.devTest tk tgt root mode fe args exp?, r7)
  | 49 :: r => do let (fid, r1) ← decString r; let (pol, r2) ← decString r1; pure (.frontSetPolicy fid pol, r2)
  | 50 :: r => do
    let (fid, r1) ← decString r; let (ag, r2) ← decString r1
    let (k, r3) ← decString r2; let (b, r4) ← decString r3
    pure (.frontAskAgent fid ag k b, r4)
  | 51 :: r => do let (fid?, r1) ← decOpt decString r; let (po, r2) ← decBoolP r1; pure (.frontApprovals fid? po, r2)
  | 52 :: r => do
    let (iid, r1) ← decNat r; let (app, r2) ← decBoolP r1; let (note, r3) ← decString r2
    pure (.frontDecideApproval iid app note, r3)
  | 53 :: r => do let (ws, r1) ← decString r; let (d, r2) ← decString r1; pure (.specAudit ws d, r2)
  | 54 :: r => some (.frontDashboard, r)
  | 55 :: r => some (.capStatus, r)
  | 56 :: r => do
    let (nc, r1) ← decNat r; let (hk, r2) ← decNat r1; let (ng, r3) ← decNat r2
    pure (.capInit nc hk ng, r3)
  | 57 :: r => do
    let (tid, r1) ← decNat r; let (mask, r2) ← decNat r1
    pure (.capCoreSplit tid mask, r2)
  | 58 :: r => do
    let (idA, r1) ← decNat r; let (idB, r2) ← decNat r1
    pure (.capCoreMerge idA idB, r2)
  | 59 :: r => do let (mask, r1) ← decNat r; pure (.capBenchActivate mask, r1)
  | 60 :: r => some (.capBenchDeactivate, r)
  | 61 :: r => do let (gid, r1) ← decNat r; pure (.capGpuCheck gid, r1)
  | 62 :: r => do
    let (bor, r1) ← decString r; let (res, r2) ← decString r1; let (ttl, r3) ← decNat r2
    pure (.capLeaseMint bor res ttl, r3)
  | 63 :: r => do let (lid, r1) ← decNat r; pure (.capLeaseReturn lid, r1)
  | 64 :: r => do
    let (lid, r1) ← decNat r; let (reason, r2) ← decString r1
    pure (.capLeaseRevoke lid reason, r2)
  | 65 :: r => do let (delta, r1) ← decNat r; pure (.capTick delta, r1)
  | 66 :: r => do let (addr, r1) ← decString r; pure (.capReclaimAgent addr, r1)
  | 67 :: r => do
    let (toAddr, r1) ← decString r; let (res, r2) ← decString r1
    let (ttl, r3) ← decNat r2; let (reason, r4) ← decString r3
    pure (.capMailRequest toAddr res ttl reason, r4)
  | 68 :: r => do
    let (bor, r1) ← decString r; let (res, r2) ← decString r1; let (ttl, r3) ← decNat r2
    pure (.capMailOffer bor res ttl, r3)
  | 69 :: r => do
    let (addr?, r1) ← decOpt decString r; let (uo, r2) ← decBoolP r1
    pure (.capMailRead addr? uo, r2)
  | 70 :: r => do let (mid, r1) ← decNat r; pure (.capMailClaim mid, r1)
  | 71 :: r => some (.sipStatus, r)
  | 72 :: r => do
    let (sid, r1) ← decString r; let (dname, r2) ← decString r1
    let (sk, r3) ← decString r2; let (stgt, r4) ← decString r3
    let (ec, r5) ← decString r4
    pure (.sipRegister sid dname sk stgt ec, r5)
  | 73 :: r => do
    let (sid, r1) ← decString r; let (exp?, r2) ← decOpt decString r1
    pure (.sipVerify sid exp?, r2)
  | 74 :: r => do
    let (fid?, r1) ← decOpt decString r
    pure (.milestoneStatus fid?, r1)
  | 75 :: r => do
    let (fid, r1) ← decString r; let (rcs, r2) ← decBoolP r1
    pure (.milestoneSeal fid rcs, r2)
  | 76 :: r => do
    let (mid, r1) ← decNat r; let (gdir?, r2) ← decOpt decString r1
    let (inc, r3) ← decBoolP r2
    pure (.milestoneSync mid gdir? inc, r3)
  | 77 :: r => do
    let (mid, r1) ← decNat r; let (gdir?, r2) ← decOpt decString r1
    pure (.milestoneVerify mid gdir?, r2)
  | 78 :: r => do
    let (lid, r1) ← decString r; let (rp, r2) ← decString r1
    let (dp, r3) ← decString r2
    pure (.dogfoodImport lid rp dp, r3)
  | _ => none

private def encRpcField (f : RpcField) : List UInt8 :=
  encString f.key ++ encString f.val

private def decRpcField (bs : List UInt8) : Option (RpcField × List UInt8) := do
  let (key, r1) ← decString bs
  let (val, r2) ← decString r1
  pure ({ key, val }, r2)

private def encRpcError (e : RpcError) : List UInt8 :=
  e.code.toU8 :: encString e.message

private def decRpcError : List UInt8 → Option (RpcError × List UInt8)
  | b :: rest => do
    let code ← RpcErrorCode.ofU8? b
    let (message, r1) ← decString rest
    pure ({ code, message }, r1)
  | [] => none

private def encRpcPayload (p : RpcPayload) : List UInt8 :=
  encString p.summary ++
  encList encRpcField p.fields ++
  encList encString p.items ++
  encOpt encAddr64 p.digest? ++
  encOpt encBytesP p.rawBytes?

private def decRpcPayload (bs : List UInt8) : Option (RpcPayload × List UInt8) := do
  let (summary, r1) ← decString bs
  let (fields, r2) ← decList decRpcField r1
  let (items, r3) ← decList decString r2
  let (digest?, r4) ← decOpt decAddr64 r3
  let (rawBytes?, r5) ← decOpt decBytesP r4
  pure ({ summary, fields, items, digest?, rawBytes? }, r5)

/-- Encode `RpcRequest` into canonical `EA 13` (`rpcSwarm`) binary `IxON v6` bytes. -/
def RpcRequest.encode (req : RpcRequest)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xEA, 0x13, ver.major, ver.minor, RPC_SUBKIND_REQUEST]
  let body :=
    encNat req.apiVersion ++ encNat req.requestId ++
    encOpt encString req.authToken? ++ encRpcOp req.op
  ByteArray.mk (hdr ++ body).toArray

/-- Decode `RpcRequest` fail-closed via `Ix.TagRegistry.peekHeader`. -/
def RpcRequest.decode (bytes : ByteArray) : Except String RpcRequest := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"rpcRequest: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .rpcSwarm do
    throw s!"rpcRequest: expected tag rpcSwarm (EA 13), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: rest =>
    unless sk == RPC_SUBKIND_REQUEST do
      throw s!"rpcRequest: expected sub-kind {RPC_SUBKIND_REQUEST}, got {sk}"
    let some (apiVersion, r1) := decNat rest | throw "rpcRequest: truncated apiVersion"
    unless apiVersion == RPC_API_VERSION do
      throw s!"rpcRequest: unsupported apiVersion {apiVersion} (expected {RPC_API_VERSION})"
    let some (requestId, r2) := decNat r1 | throw "rpcRequest: truncated requestId"
    let some (authToken?, r3) := decOpt decString r2 | throw "rpcRequest: truncated authToken?"
    let some (op, r4) := decRpcOp r3 | throw "rpcRequest: malformed or unknown RpcOp"
    unless r4.isEmpty do throw s!"rpcRequest: {r4.length} trailing bytes"
    pure { apiVersion, requestId, authToken?, op }
  | [] => throw "rpcRequest: missing sub-kind byte"

/-- Encode `RpcResponse` into canonical `EA 13` (`rpcSwarm`) binary `IxON v6` bytes. -/
def RpcResponse.encode (resp : RpcResponse)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xEA, 0x13, ver.major, ver.minor, RPC_SUBKIND_RESPONSE]
  let body :=
    encNat resp.apiVersion ++ encNat resp.requestId ++
    encBoolP resp.ok ++ encBoolP resp.persisted ++
    encRpcPayload resp.payload ++ encOpt encRpcError resp.error?
  ByteArray.mk (hdr ++ body).toArray

/-- Decode `RpcResponse` fail-closed via `Ix.TagRegistry.peekHeader`. -/
def RpcResponse.decode (bytes : ByteArray) : Except String RpcResponse := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"rpcResponse: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .rpcSwarm do
    throw s!"rpcResponse: expected tag rpcSwarm (EA 13), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: rest =>
    unless sk == RPC_SUBKIND_RESPONSE do
      throw s!"rpcResponse: expected sub-kind {RPC_SUBKIND_RESPONSE}, got {sk}"
    let some (apiVersion, r1) := decNat rest | throw "rpcResponse: truncated apiVersion"
    unless apiVersion == RPC_API_VERSION do
      throw s!"rpcResponse: unsupported apiVersion {apiVersion} (expected {RPC_API_VERSION})"
    let some (requestId, r2) := decNat r1 | throw "rpcResponse: truncated requestId"
    let some (ok, r3) := decBoolP r2 | throw "rpcResponse: truncated ok"
    let some (persisted, r4) := decBoolP r3 | throw "rpcResponse: truncated persisted"
    let some (payload, r5) := decRpcPayload r4 | throw "rpcResponse: truncated payload"
    let some (error?, r6) := decOpt decRpcError r5 | throw "rpcResponse: truncated error?"
    unless r6.isEmpty do throw s!"rpcResponse: {r6.length} trailing bytes"
    pure { apiVersion, requestId, ok, persisted, payload, error? }
  | [] => throw "rpcResponse: missing sub-kind byte"

/-- Wrap a binary `IxON v6` frame with its 4-byte little-endian length prefix, failing closed
    if `payload.size > 0xFFFFFFFF` instead of truncating `UInt32`. -/
def frameWithLength (payload : ByteArray) : Except String ByteArray := do
  if payload.size > 0xFFFFFFFF then
    throw s!"rpcFrame: payload size {payload.size} exceeds 32-bit length header limit (0xFFFFFFFF)"
  let lenHdr := ByteArray.mk (encU32LE payload.size.toUInt32).toArray
  pure (lenHdr ++ payload)

/-- Unframe a single length-prefixed binary `IxON v6` frame (enforcing exact length). -/
def unframeWithLength (framed : ByteArray) (maxBytes : Nat := 16 * 1024 * 1024) :
    Except String ByteArray := do
  if framed.size < 4 then
    throw "rpcFrame: truncated 4-byte length header"
  let some (len32, _) := decU32LE (framed.extract 0 4).data.toList
    | throw "rpcFrame: invalid length header"
  let len := len32.toNat
  if len > maxBytes then
    throw s!"rpcFrame: length {len} exceeds max {maxBytes}"
  if framed.size != 4 + len then
    throw s!"rpcFrame: frame size mismatch (header={len}, actual={framed.size - 4})"
  pure (framed.extract 4 (4 + len))

/-! ## Section 4: Ergonomic `.ixon` CLI Rendering via `IxDE.IxonData` (ZERO JSON!) -/

def rpcErrorSpec : StructSpec := {
  name := "IxDE.Rpc.Error"
  fields := [
    { name := "code", ty := .string },
    { name := "message", ty := .string }
  ]
}

def rpcFieldSpec : StructSpec := {
  name := "IxDE.Rpc.Field"
  fields := [
    { name := "key", ty := .string },
    { name := "val", ty := .string }
  ]
}

def rpcResponseSpec : StructSpec := {
  name := "IxDE.Rpc.Response"
  fields := [
    { name := "apiVersion", ty := .nat, default? := some (.nat RPC_API_VERSION) },
    { name := "requestId", ty := .nat, default? := some (.nat 1) },
    { name := "ok", ty := .bool },
    { name := "persisted", ty := .bool, default? := some (.bool false) },
    { name := "exitCode", ty := .nat, default? := some (.nat 0) },
    { name := "summary", ty := .string, default? := some (.string "") },
    { name := "fields", ty := .list (.named "IxDE.Rpc.Field"),
      default? := some (.list (.named "IxDE.Rpc.Field") []) },
    { name := "items", ty := .list .string, default? := some (.list .string []) },
    { name := "digest", ty := .option .address, default? := some (.option .address none) },
    { name := "error", ty := .option (.named "IxDE.Rpc.Error"),
      default? := some (.option (.named "IxDE.Rpc.Error") none) }
  ]
}

/-- Schema environment for ergonomic `.ixon` CLI output of all `ixde-server` RPC responses. -/
def rpcSchemaEnv : SchemaEnv :=
  SchemaEnv.empty
    |>.addStruct rpcErrorSpec
    |>.addStruct rpcFieldSpec
    |>.addStruct rpcResponseSpec

/-- Convert `RpcResponse` to a canonical schema-conformant `IxDE.IxonData.DataVal`. -/
def RpcResponse.toDataVal (r : RpcResponse) : DataVal :=
  let fieldsVal : DataVal := .list (.named "IxDE.Rpc.Field") <|
    r.payload.fields.map fun f =>
      .structVal "IxDE.Rpc.Field" [("key", .string f.key), ("val", .string f.val)]
  let itemsVal : DataVal := .list .string (r.payload.items.map DataVal.string)
  let digVal : DataVal := .option .address (r.payload.digest?.map DataVal.address)
  let errVal : DataVal := .option (.named "IxDE.Rpc.Error") <|
    r.error?.map fun e =>
      .structVal "IxDE.Rpc.Error" [("code", .string e.code.codeString), ("message", .string e.message)]
  .structVal "IxDE.Rpc.Response" [
    ("apiVersion", .nat r.apiVersion),
    ("requestId", .nat r.requestId),
    ("ok", .bool r.ok),
    ("persisted", .bool r.persisted),
    ("exitCode", .nat r.cliExitCode.toNat),
    ("summary", .string r.payload.summary),
    ("fields", fieldsVal),
    ("items", itemsVal),
    ("digest", digVal),
    ("error", errVal)
  ]

/-- Render `RpcResponse` as ergonomic, schema-typed `.ixon` text via `IxDE.IxonData` (ZERO JSON!). -/
def RpcResponse.renderIxon (r : RpcResponse) (omitDefaults : Bool := true) : String :=
  printDocument rpcSchemaEnv (.named "IxDE.Rpc.Response") r.toDataVal
    { includeSchemaHeader := true, omitDefaults }

/-- Compile `RpcResponse` into verified closed `IxON v6` via `IxDE.IxonData.compileData`. -/
def RpcResponse.compileIxonData (r : RpcResponse) : Except IxonDataError CompiledData :=
  compileData rpcSchemaEnv (.named "IxDE.Rpc.Response") r.toDataVal

/-! ## Section 5: Single-Source `Help` Registry (Auto-Adapting Worker vs Main-Agent Forms) -/

namespace Help

structure CommandSpec where
  name          : String
  group         : String
  takesLane     : Bool := true
  args          : String := ""
  workerAllowed : Bool := true
  mutates       : Bool := false
  summary       : String
  notes         : List String := []
  deriving BEq, Repr, Inhabited

def commands : List CommandSpec := [
  { name := "serve", group := "Server & Lifecycle", takesLane := false, workerAllowed := false
    args := "--repo <dir> [--socket <path>]"
    summary := "Start the 0o600 binary-framed IxON v6 ixde-server control plane." },
  { name := "ping", group := "Server & Lifecycle", takesLane := false
    summary := "Ping the running ixde-server." },
  { name := "new", group := "Server & Lifecycle", takesLane := false, workerAllowed := false
    args := "<lane-id>"
    summary := "Create a new isolated lane over the repository." },
  { name := "fork", group := "Server & Lifecycle", workerAllowed := true
    args := "<child-lane-id>"
    summary := "Fork a child lane under a lane (delegated workers may fork within their subtree)." },
  { name := "delegate", group := "Server & Lifecycle", workerAllowed := false
    args := "<participant> <agent>"
    summary := "Mint a lane-subtree capability token for a delegated worker." },
  { name := "revoke", group := "Server & Lifecycle", workerAllowed := false
    summary := "Retire all delegated tokens of a lane to status-only (LANE_CLOSED)." },
  { name := "status", group := "Server & Lifecycle", workerAllowed := true
    summary := "Report lane state (still allowed on retired tokens after finish/discard)." },
  { name := "finish", group := "Server & Lifecycle", workerAllowed := true
    summary := "Freeze a lane and retire its delegated write tokens to status-only." },
  { name := "list", group := "Server & Lifecycle", takesLane := false, workerAllowed := false
    summary := "List all lanes and their states." },
  { name := "declarations", group := "Inspect & Prove", args := "<file> [--format ixon|wire]"
    summary := "List file declarations with kinds, lines, and B2M16 addresses." },
  { name := "show", group := "Inspect & Prove", args := "<file> <declaration> [--format ixon|wire]"
    summary := "Show declaration source (supports unique-suffix matching)." },
  { name := "context", group := "Inspect & Prove", args := "<file> <declaration> [--format ixon|wire]"
    summary := "Inspect elaborated signature, binders, axioms, and B2M16 address." },
  { name := "goals", group := "Inspect & Prove", args := "<file> <declaration> [--format ixon|wire]"
    summary := "Extract structured open goals directly from MetaV2State (zero stdout scraping)." },
  { name := "prove", group := "Inspect & Prove", mutates := true
    args := "<file> <declaration> --proof <body|-> [--check-only] [--format ixon|wire]"
    summary := "Check and persist a declaration proof with 8-try optimistic CAS rebase." },
  { name := "prove-session", group := "Inspect & Prove", mutates := true
    args := "<file>"
    summary := "Warm multi-declaration binary IxON v6 framed proof session (zero NDJSON)." },
  { name := "extract-sorry", group := "Inspect & Prove", mutates := true
    args := "<file> <declaration> --name <helper> [--check-only]"
    summary := "Extract a sorry into a standalone helper theorem." },
  { name := "extract-goal", group := "Inspect & Prove", mutates := true
    args := "<file> <declaration> --name <helper> [--check-only]"
    summary := "Extract an open goal into a standalone helper theorem." },
  { name := "extract-have", group := "Inspect & Prove", mutates := true
    args := "<file> <declaration> --have <h> --name <helper> [--check-only]"
    summary := "Lift a tactic `have` statement into a top-level helper theorem." },
  { name := "verify", group := "Verify & Certify",
    args := "<file> <declaration> [--no-sorry] [--no-new-axioms] [--no-unsafe] [--expected-type <ty>] [--affected]"
    summary := "Verify policy invariants with isolated baseline axioms and ElabClaimV2 emission." },
  { name := "goal", group := "Goals & Swarm", takesLane := false
    args := "create|split|revise|accept|list ..."
    summary := "Manage hierarchical proof-gated goals (accept runs verify --no-sorry --affected)." },
  { name := "inbox", group := "Goals & Swarm", takesLane := false
    args := "send|read|ack ..."
    summary := "Typed cursor & dedup commutative swarm inbox." },
  { name := "submit", group := "Integrate", workerAllowed := false, mutates := true
    summary := "Publish lane changes through a pre-mutation journaled transaction." },
  { name := "front", group := "Fronts & Shared Store", takesLane := false
    args := "create|list|status|agent-register|agent-update|merge ..."
    summary := "Manage team-visible Lines of Work (Fronts) and disjoint agent sessions." },
  { name := "store", group := "Fronts & Shared Store", takesLane := false
    args := "put|decls|diff|undo|resolve ..."
    summary := "Populate and diff the shared 64B B2M16 PreIxon JJ semantic store." },
  { name := "dev-compile", group := "Dev Build & Sandbox", takesLane := false
    args := "<workspace|lane-file|ixe> <target> <root> [--mode exe|ixsip] [--frontend native|ix|ixe]"
    summary := "Compile through the server-wide shared ixcc-dev content cache (L1 addr + L2 templateHash)." },
  { name := "dev-test", group := "Dev Build & Sandbox", takesLane := false
    args := "<workspace|lane-file|ixe> <target> <root> [--mode exe|ixsip] [--expect <val>] [args...]"
    summary := "Compile via ixcc-dev and run in a confined seccomp --exe or 4-core ixosd-native SIP sandbox." },
  { name := "front-ask", group := "Teammate Interaction & Audit", takesLane := false
    args := "<front-id> <agent> <question|info|suggestion|request> <body>"
    summary := "Send a teammate message to a Front's agent (routed through owner approval policy)." },
  { name := "front-approvals", group := "Teammate Interaction & Audit", takesLane := false
    args := "[<front-id>] [--pending-only] | approve/reject <id>"
    summary := "Inspect or decide owner-gated teammate interactions." },
  { name := "spec-audit", group := "Teammate Interaction & Audit", takesLane := false
    args := "<workspace> <declaration>"
    summary := "WYSIWYS Rule R1 Ixsy + elaborated IxON v6 spec, axiom fence, and dependency navigator." },
  { name := "cap.status", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true
    summary := "Inspect hardware core-set tokens, BenchCap quiet mode, exclusive GPUs, leases, and mail." },
  { name := "cap.init", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := false, mutates := true
    args := "<numCores> <hkCount> <numGpus>"
    summary := "Initialize the hardware resource pool with reserved housekeeping cores and exclusive GPUs." },
  { name := "cap.core.split", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<tokId> <subMask|0xhex>"
    summary := "Linearly split an owned compute CoreSetCap token into two disjoint non-empty sub-tokens." },
  { name := "cap.core.merge", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<idA> <idB>"
    summary := "Merge two disjoint unleased CoreSetCap tokens owned by the caller." },
  { name := "cap.bench.activate", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "[exclusiveCoreMask|0xhex]"
    summary := "Activate exclusive BenchCap quiet-benchmark mode (never starves housekeeping cores)." },
  { name := "cap.bench.deactivate", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    summary := "Deactivate BenchCap quiet-benchmark mode." },
  { name := "cap.gpu.check", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true
    args := "[gpuId]"
    summary := "Verify caller holds exclusive access to gpu:<gpuId> and report its VRAM scrub epoch." },
  { name := "cap.lease.mint", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<borrower> <resource> <ttl>"
    summary := "Directly mint an active revocable lease (LeaseCap, RevokeCap) with mandatory handoff scrub." },
  { name := "cap.lease.return", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<leaseId>"
    summary := "Voluntarily return an active lease as borrower (scrubs GPU / deactivates bench and notifies lender)." },
  { name := "cap.lease.revoke", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<leaseId> [reason...]"
    summary := "Exercise RevokeCap as lender or owner to reclaim a live lease and send a revokeNotice mail." },
  { name := "cap.tick", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := false, mutates := true
    args := "[delta]"
    summary := "Advance logical pool ticks and auto-reclaim expired active and unread in-mail leases." },
  { name := "cap.crash", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := false, mutates := true
    args := "<agentAddr>"
    summary := "Simulate or trigger crash reclamation of all live leases and BenchCap held by an agent." },
  { name := "mail.request", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<toAddr> <resource> <ttl> <reason...>"
    summary := "Send a capability-mail request asking to borrow a hardware resource." },
  { name := "mail.offer", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<borrower> <resource> <ttl>"
    summary := "Atomically lock a resource into in-mail transit, scrub handoff state, and deliver a lease offer." },
  { name := "mail.read", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true
    args := "[--addr <addr>] [--unread]"
    summary := "Read capability mail entries (non-owners are strictly confined to their own mailbox)." },
  { name := "mail.claim", group := "Resource Capabilities & Mail", takesLane := false, workerAllowed := true, mutates := true
    args := "<mailId>"
    summary := "Claim an unexpired unread offerLease addressed to the caller, activating the lease." },
  { name := "sip.status", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := true
    summary := "Inspect self-hosting SIP convergence stages, slab telemetry, and verified digests." },
  { name := "sip.register", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := false, mutates := true
    args := "<serviceId> <sourceKind> <sourceTarget> <entryConst> <displayName...>"
    summary := "Register a tracked self-hosting service in the convergence registry." },
  { name := "sip.verify", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := false, mutates := true
    args := "<serviceId> [--expect <marker>]"
    summary := "Run live native-binary or 4-core ixosd-native SIP verification and promote on zero-leak receipt." },
  { name := "milestone.status", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := true
    args := "[--front <frontId>]"
    summary := "Inspect sealed certified milestones, monotonic PQ IxNS epochs, and 3B Git-Diet sync status." },
  { name := "milestone.seal", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := false, mutates := true
    args := "<frontId> [--allow-wip]"
    summary := "Audit a Front workspace and seal an F8 03 + <500 KiB CertiWHIR F9 04 + PQ SLH-DSA IxNS milestone." },
  { name := "milestone.sync", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := false, mutates := true
    args := "<milestoneId> [--git-dir <path>] [--no-cache]"
    summary := "Sync a sealed milestone to a SHA-256 + reftable Git repo under Class-Based 3B Git-Diet." },
  { name := "milestone.verify", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := true
    args := "<milestoneId> [--git-dir <path>]"
    summary := "Verify git fsck, PQ SLH-DSA IxNS signature, inline CertiWHIR proof, and IXPT v1.0 cache hydration." },
  { name := "dogfood.import", group := "Self-Hosting Convergence & Milestones", takesLane := false, workerAllowed := true, mutates := true
    args := "<laneId> <repoRelPath> <destRelPath>"
    summary := "Import a confined repository source file into a disjoint agent lane for dogfooding." }
]

def find? (name : String) : Option CommandSpec :=
  commands.find? (·.name == name)

def usageLine (cmd : CommandSpec) (workerMode : Bool) : String :=
  let lanePart := if cmd.takesLane && !workerMode then " <lane>" else ""
  let argPart := if cmd.args.isEmpty then "" else " " ++ cmd.args
  s!"ixde {cmd.name}{lanePart}{argPart}"

/-- Render global help auto-adapted for either main-agent (`workerMode = false`)
    or delegated-worker (`workerMode = true`, omitting `<lane>` and admin-only commands). -/
def renderGlobal (workerMode : Bool) : String :=
  let visible := if workerMode then commands.filter (·.workerAllowed) else commands
  let hdr := if workerMode then "ixde (delegated worker mode — lane bound by token)\n"
             else "ixde 0.7 (IxON v6 binary RPC / ergonomic .ixon CLI — ZERO JSON)\n"
  let lines := visible.map fun c => s!"  {usageLine c workerMode}\n      {c.summary}"
  hdr ++ "\n".intercalate lines

def renderCommand (name : String) (workerMode : Bool) : Option String :=
  match find? name with
  | none => none
  | some c =>
    if workerMode && !c.workerAllowed then none
    else
      let mutNote := if c.mutates then "\n  (mutates lane state; reports persisted := true/false)" else ""
      let notesStr := if c.notes.isEmpty then "" else "\n" ++ "\n".intercalate (c.notes.map ("  - " ++ ·))
      some (s!"Usage: {usageLine c workerMode}\n  {c.summary}{mutNote}{notesStr}")

end Help

/-! ## Section 6: Machine-Checked Protocol & Exit-Code Soundness Theorems -/

theorem rpcErrorCode_roundtrip (c : RpcErrorCode) :
    RpcErrorCode.ofU8? c.toU8 = some c := by
  cases c <;> rfl

theorem cliExitCode_success_zero (reqId : Nat) (p : RpcPayload) (pers : Bool) :
    (RpcResponse.success reqId p pers).cliExitCode = 0 := rfl

theorem cliExitCode_usageError_two (reqId : Nat) (msg : String) :
    (RpcResponse.failure reqId .usageError msg).cliExitCode = 2 := rfl

theorem cliExitCode_laneClosed_one (reqId : Nat) (msg : String) :
    (RpcResponse.failure reqId .laneClosed msg).cliExitCode = 1 := rfl

theorem rpcRequest_rejects_dev_version :
    (RpcRequest.decode (ByteArray.mk #[0xEA, 0x13, 0xFF, 0x00, 0x01, 0x01, 0x01, 0x00, 0x00])).isOk = false := by
  decide

theorem rpcResponse_rejects_wrong_tag :
    (RpcResponse.decode (ByteArray.mk #[0xE9, 0x1D, 0x00, 0x06, 0x02])).isOk = false := by
  decide

theorem rpcRequest_rejects_wrong_apiVersion :
    (RpcRequest.decode (ByteArray.mk #[0xEA, 0x13, 0x00, 0x06, 0x01, 0x02, 0x01, 0x00, 0x00])).isOk = false := by
  decide

theorem rpcResponse_rejects_wrong_apiVersion :
    (RpcResponse.decode (ByteArray.mk #[0xEA, 0x13, 0x00, 0x06, 0x02, 0x02, 0x01, 0x01, 0x00])).isOk = false := by
  decide

end IxDE.Server.Proto
