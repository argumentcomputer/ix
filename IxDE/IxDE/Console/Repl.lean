import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.IxonData
import IxDE.Server.Proto
import IxDE.Server.Dispatcher
import IxDE.Wiki.Core
import IxDE.Issues.Core
import IxDE.Issues.Reviews
import IxDE.AgentM.Meter
import IxDE.TraceCert.Cover
import IxDE.TraceCert.Kernel
import IxDE.Infra.Spec
import IxDE.Infra.Machine
import IxDE.Console.Ixsy
import IxDE.Console.Html

/-!
# `IxDE.Console.Repl` — Closed-Registry REPL/CLI Renderer (ZERO JSON!)

Implements the **IxDE 0.7 Gate G5** closed-registry console command dispatcher across:
- `IxDE.Server.Dispatcher` (`server.ping`, `server.status`, `server.lanes`, `server.help`)
- `IxDE.Wiki` (`wiki.list`, `wiki.read`, `wiki.backlinks`, `wiki.plans`, `wiki.llms`, `wiki.promote`)
- `IxDE.Issues` (`issue.list`, `issue.show`, `review.show`, `review.diff`)
- `IxDE.AgentM` & `IxDE.TraceCert` (`agent.budget`, `agent.cover`)
- `IxDE.Infra` (`infra.plan`, `infra.status`)
- `IxDE.Console.Ixsy` (`ixsy.view`)
- `IxDE.Console.Html` (`web.preview`)

Every response renders either as **ergonomic `.ixon`** via `IxDE.IxonData.printDocument` (ZERO JSON!)
or as **canonical binary `IxON v6` wire bytes (`E9 0F` `toolReport`)**. Any command name outside the
closed `consoleRegistry` fails closed (`lookupClosedCommand_mem_iff`).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Console.Repl

open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.IxonData
open IxDE.Server.Proto
open IxDE.Server.Dispatcher
open IxDE.Wiki
open IxDE.Wiki.Wire
open IxDE.Issues
open IxDE.Issues.Reviews
open IxDE.TraceCert
open IxDE.Infra
open IxDE.Console.Ixsy
open IxDE.Console.Html

/-! ## 1. Closed Command Registry -/

inductive ConsoleFormat where
  | ixon
  | wire
  | plainText
  deriving BEq, DecidableEq, Repr, Inhabited

inductive ConsoleSubsystem where
  | server
  | front
  | store
  | dev
  | cap
  | convergence
  | wiki
  | issues
  | agent
  | infra
  | ixsy
  | web
  deriving BEq, DecidableEq, Repr, Inhabited

def ConsoleSubsystem.render : ConsoleSubsystem → String
  | .server => "server"
  | .front  => "front"
  | .store  => "store"
  | .dev    => "dev"
  | .cap    => "cap"
  | .convergence => "convergence"
  | .wiki   => "wiki"
  | .issues => "issues"
  | .agent  => "agent"
  | .infra  => "infra"
  | .ixsy   => "ixsy"
  | .web    => "web"

/-- Closed enumeration of registered console commands (zero open shell eval!). -/
inductive ClosedCommandId where
  | serverPing
  | serverStatus
  | serverLanes
  | serverHelp
  | serverWarm
  | frontCreate
  | frontList
  | frontStatus
  | frontAgentRegister
  | frontAgentUpdate
  | frontMerge
  | frontPolicy
  | frontAsk
  | frontApprovals
  | frontApprove
  | frontReject
  | frontDashboard
  | specAudit
  | storePut
  | storeDecls
  | storeDiff
  | storeUndo
  | storeResolve
  | devCompile
  | devTest
  | laneNew
  | laneFork
  | laneDelegate
  | laneFinish
  | laneRead
  | laneWrite
  | laneSubmit
  | inboxSend
  | inboxRead
  | inboxAck
  | capStatus
  | capInit
  | capCoreSplit
  | capCoreMerge
  | capBenchActivate
  | capBenchDeactivate
  | capGpuCheck
  | capLeaseMint
  | capLeaseReturn
  | capLeaseRevoke
  | capTick
  | capCrash
  | mailRequest
  | mailOffer
  | mailRead
  | mailClaim
  | sipStatus
  | sipRegister
  | sipVerify
  | milestoneStatus
  | milestoneSeal
  | milestoneSync
  | milestoneVerify
  | dogfoodImport
  | wikiList
  | wikiRead
  | wikiBacklinks
  | wikiPlans
  | wikiLlms
  | wikiPromote
  | issueList
  | issueShow
  | reviewShow
  | reviewDiff
  | agentBudget
  | agentCover
  | infraPlan
  | infraStatus
  | ixsyView
  | webPreview
  deriving BEq, DecidableEq, Repr, Inhabited

structure ConsoleCommandSpec where
  id        : ClosedCommandId
  name      : String
  subsystem : ConsoleSubsystem
  readOnly  : Bool := true
  summary   : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The single closed registry of all legal `ixde` console commands. -/
def consoleRegistry : List ConsoleCommandSpec := [
  { id := .serverPing,         name := "server.ping",          subsystem := .server, summary := "Ping ixde-server over IxON v6 RPC." },
  { id := .serverStatus,       name := "server.status",        subsystem := .server, summary := "Query lane status via ixde-server." },
  { id := .serverLanes,        name := "server.lanes",         subsystem := .server, summary := "List all lanes via ixde-server." },
  { id := .serverHelp,         name := "server.help",          subsystem := .server, summary := "Render ixde-server Help registry." },
  { id := .serverWarm,         name := "server.warm",          subsystem := .server, summary := "Inspect server WarmEnvCache statistics." },
  { id := .frontCreate,        name := "front.create",         subsystem := .front,  readOnly := false, summary := "Register a new Front (Line of Work) with paired lane & JJ workspace." },
  { id := .frontList,          name := "front.list",           subsystem := .front,  summary := "List all team-visible Fronts, owners, and active agents." },
  { id := .frontStatus,        name := "front.status",         subsystem := .front,  summary := "Inspect a Front's declarations, conflicts, agents, and build/test status." },
  { id := .frontAgentRegister, name := "front.agent.register", subsystem := .front,  readOnly := false, summary := "Register a disjoint agent session on a Front and mint its scoped token." },
  { id := .frontAgentUpdate,   name := "front.agent.update",   subsystem := .front,  readOnly := false, summary := "Report live status & activity for an agent session." },
  { id := .frontMerge,         name := "front.merge",          subsystem := .front,  readOnly := false, summary := "3-way semantic merge of an agent's JJ workspace back into its Front." },
  { id := .frontPolicy,        name := "front.policy",         subsystem := .front,  readOnly := false, summary := "Set Front teammate approval policy (require-owner|auto-questions|closed)." },
  { id := .frontAsk,           name := "front.ask",            subsystem := .front,  readOnly := false, summary := "Send teammate interaction (question|info|suggestion|request) to a Front's agent." },
  { id := .frontApprovals,     name := "front.approvals",      subsystem := .front,  summary := "List teammate↔agent interactions and pending owner approvals." },
  { id := .frontApprove,       name := "front.approve",        subsystem := .front,  readOnly := false, summary := "Approve a pending teammate interaction and deliver it to the agent's inbox." },
  { id := .frontReject,        name := "front.reject",         subsystem := .front,  readOnly := false, summary := "Reject a pending teammate interaction (leaves agent inbox untouched)." },
  { id := .frontDashboard,     name := "front.dashboard",      subsystem := .front,  summary := "Show team-wide live Fronts, active agents, and pending approval counts." },
  { id := .specAudit,          name := "spec.audit",           subsystem := .ixsy,   summary := "WYSIWYS Rule R1 Ixsy + elaborated IxON v6 spec, axioms, and dependency audit." },
  { id := .storePut,           name := "store.put",            subsystem := .store,  readOnly := false, summary := "Put an α-invariant PreDecl S-expr into a disjoint JJ workspace." },
  { id := .storeDecls,         name := "store.decls",          subsystem := .store,  summary := "List declarations and conflicts in a JJ workspace." },
  { id := .storeDiff,          name := "store.diff",           subsystem := .store,  summary := "Compute semantic declaration diff between two JJ workspaces." },
  { id := .storeUndo,          name := "store.undo",           subsystem := .store,  readOnly := false, summary := "Rewind a JJ workspace to its previous revision without disturbing siblings." },
  { id := .storeResolve,       name := "store.resolve",        subsystem := .store,  readOnly := false, summary := "Resolve a first-class semantic conflict in a JJ workspace." },
  { id := .devCompile,         name := "dev.compile",          subsystem := .dev,    summary := "Compile workspace/lane-file/ixe via server-wide shared ixcc-dev cache." },
  { id := .devTest,            name := "dev.test",             subsystem := .dev,    summary := "Compile via ixcc-dev and run in a confined seccomp --exe or ixosd-native SIP sandbox." },
  { id := .laneNew,            name := "lane.new",             subsystem := .server, readOnly := false, summary := "Create a new isolated file lane." },
  { id := .laneFork,           name := "lane.fork",            subsystem := .server, readOnly := false, summary := "Fork a child lane from a parent lane." },
  { id := .laneDelegate,       name := "lane.delegate",        subsystem := .server, readOnly := false, summary := "Mint a scoped CSPRNG capability token for a lane subtree." },
  { id := .laneFinish,         name := "lane.finish",          subsystem := .server, readOnly := false, summary := "Finish a lane and retire its delegated write tokens (LANE_CLOSED)." },
  { id := .laneRead,           name := "lane.read",            subsystem := .server, summary := "Read a confined file from a lane overlay or repository." },
  { id := .laneWrite,          name := "lane.write",           subsystem := .server, readOnly := false, summary := "Write a confined file into a lane overlay." },
  { id := .laneSubmit,         name := "lane.submit",          subsystem := .server, readOnly := false, summary := "Submit lane changes through a journaled transaction." },
  { id := .inboxSend,          name := "inbox.send",           subsystem := .server, readOnly := false, summary := "Send a typed message to a principal/agent inbox." },
  { id := .inboxRead,          name := "inbox.read",           subsystem := .server, summary := "Read messages from a principal/agent inbox." },
  { id := .inboxAck,           name := "inbox.ack",            subsystem := .server, readOnly := false, summary := "Advance inbox read cursor monotonically." },
  { id := .capStatus,          name := "cap.status",           subsystem := .cap,    summary := "Inspect hardware core-set tokens, BenchCap quiet mode, GPUs, leases, and capability mail." },
  { id := .capInit,            name := "cap.init",             subsystem := .cap,    readOnly := false, summary := "Initialize the hardware resource pool with reserved housekeeping cores and exclusive GPUs." },
  { id := .capCoreSplit,       name := "cap.core.split",       subsystem := .cap,    readOnly := false, summary := "Split a compute CoreSetCap token into two disjoint non-empty sub-tokens (decimal or 0x hex mask)." },
  { id := .capCoreMerge,       name := "cap.core.merge",       subsystem := .cap,    readOnly := false, summary := "Merge two disjoint unleased CoreSetCap tokens owned by the caller." },
  { id := .capBenchActivate,   name := "cap.bench.activate",   subsystem := .cap,    readOnly := false, summary := "Activate BenchCap quiet-benchmark mode (never starves reserved housekeeping cores)." },
  { id := .capBenchDeactivate, name := "cap.bench.deactivate", subsystem := .cap,    readOnly := false, summary := "Deactivate BenchCap quiet-benchmark mode." },
  { id := .capGpuCheck,        name := "cap.gpu.check",        subsystem := .cap,    summary := "Verify caller holds exclusive GPU capability and report its VRAM scrub epoch." },
  { id := .capLeaseMint,       name := "cap.lease.mint",       subsystem := .cap,    readOnly := false, summary := "Directly mint an active revocable lease (LeaseCap, RevokeCap) with mandatory handoff scrub." },
  { id := .capLeaseReturn,     name := "cap.lease.return",     subsystem := .cap,    readOnly := false, summary := "Voluntarily return an active lease as borrower (scrubs resource and notifies lender)." },
  { id := .capLeaseRevoke,     name := "cap.lease.revoke",     subsystem := .cap,    readOnly := false, summary := "Revoke a live lease via RevokeCap as lender or owner and send revokeNotice mail." },
  { id := .capTick,            name := "cap.tick",             subsystem := .cap,    readOnly := false, summary := "Advance logical pool ticks and auto-reclaim expired active and unread in-mail leases." },
  { id := .capCrash,           name := "cap.crash",            subsystem := .cap,    readOnly := false, summary := "Reclaim all live leases and deactivate BenchCap held by a crashed agent." },
  { id := .mailRequest,        name := "mail.request",         subsystem := .cap,    readOnly := false, summary := "Send a capability-mail request asking to borrow a hardware resource." },
  { id := .mailOffer,          name := "mail.offer",           subsystem := .cap,    readOnly := false, summary := "Atomically lock a resource in-transit, scrub handoff state, and offer a revocable lease via mail." },
  { id := .mailRead,           name := "mail.read",            subsystem := .cap,    summary := "Read capability mail entries (non-owners are strictly confined to their own mailbox)." },
  { id := .mailClaim,          name := "mail.claim",           subsystem := .cap,    readOnly := false, summary := "Claim an unexpired unread offerLease addressed to the caller." },
  { id := .sipStatus,          name := "sip.status",           subsystem := .convergence, summary := "Inspect self-hosting SIP convergence stages, slab telemetry, and digests." },
  { id := .sipRegister,        name := "sip.register",         subsystem := .convergence, readOnly := false, summary := "Register a tracked self-hosting service in the convergence registry." },
  { id := .sipVerify,          name := "sip.verify",           subsystem := .convergence, readOnly := false, summary := "Run live native-binary or 4-core ixosd-native SIP verification and promote on zero leaks." },
  { id := .milestoneStatus,    name := "milestone.status",     subsystem := .convergence, summary := "Inspect sealed certified milestones, monotonic PQ IxNS epochs, and 3B Git-Diet sync status." },
  { id := .milestoneSeal,      name := "milestone.seal",       subsystem := .convergence, readOnly := false, summary := "Audit a Front and seal an F8 03 + <500 KiB CertiWHIR F9 04 + PQ SLH-DSA IxNS milestone." },
  { id := .milestoneSync,      name := "milestone.sync",       subsystem := .convergence, readOnly := false, summary := "Sync a sealed milestone to SHA-256 + reftable Git under Class-Based 3B Git-Diet." },
  { id := .milestoneVerify,    name := "milestone.verify",     subsystem := .convergence, summary := "Verify git fsck, PQ SLH-DSA IxNS signature, inline CertiWHIR proof, and IXPT cache hydration." },
  { id := .dogfoodImport,      name := "dogfood.import",       subsystem := .convergence, readOnly := false, summary := "Import a confined repository source file into a disjoint agent lane for dogfooding." },
  { id := .wikiList,           name := "wiki.list",            subsystem := .wiki,   summary := "List materialized wiki pages." },
  { id := .wikiRead,      name := "wiki.read",      subsystem := .wiki,   summary := "Read a materialized wiki page." },
  { id := .wikiBacklinks, name := "wiki.backlinks", subsystem := .wiki,   summary := "Inspect deterministic wiki backlinks." },
  { id := .wikiPlans,     name := "wiki.plans",     subsystem := .wiki,   summary := "Generate ergonomic /plans.ixon (ZERO JSON)." },
  { id := .wikiLlms,      name := "wiki.llms",      subsystem := .wiki,   summary := "Generate plain-text /llms.txt index." },
  { id := .wikiPromote,   name := "wiki.promote",   subsystem := .wiki,   readOnly := false,
    summary := "Copy-only promote verified wiki page to docs/<slug>.md." },
  { id := .issueList,     name := "issue.list",     subsystem := .issues, summary := "List tracked proof-gated issues." },
  { id := .issueShow,     name := "issue.show",     subsystem := .issues, summary := "Show folded issue state and witnesses." },
  { id := .reviewShow,    name := "review.show",    subsystem := .issues, summary := "Show folded review record & PQ status." },
  { id := .reviewDiff,    name := "review.diff",    subsystem := .issues, summary := "Inspect Case A-D semantic review diff." },
  { id := .agentBudget,   name := "agent.budget",   subsystem := .agent,  summary := "Inspect 12-D AgentM BudgetAccount & Stop lane." },
  { id := .agentCover,    name := "agent.cover",    subsystem := .agent,  summary := "Inspect progressive proof cover (a <= p <= c)." },
  { id := .infraPlan,     name := "infra.plan",     subsystem := .infra,  summary := "Run pure dryRunPlan over InfraFleetSpec." },
  { id := .infraStatus,   name := "infra.status",   subsystem := .infra,  summary := "Inspect read-only fleet status & remaining budget." },
  { id := .ixsyView,      name := "ixsy.view",      subsystem := .ixsy,   summary := "Render closed IxON v6 object with Rule R1 renderContext." },
  { id := .webPreview,    name := "web.preview",    subsystem := .web,    summary := "Render strict-CSP 127.0.0.1 read-only HTML projection." }
]

/-- Lookup a command strictly inside the closed `consoleRegistry`. -/
def lookupClosedCommand (cmdName : String) : Option ConsoleCommandSpec :=
  consoleRegistry.find? (·.name == cmdName)

/-! ## 2. Console Response Type, Ergonomic `.ixon` Rendering & `E9 0F` Binary Wire Codec -/

structure ConsoleField where
  key : String
  val : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured console response rendered either as ergonomic `.ixon` (via `IxDE.IxonData`, ZERO JSON!)
    or canonical binary `E9 0F` (`toolReport`) wire bytes. -/
structure ConsoleResponse where
  command : String
  ok      : Bool
  summary : String
  fields  : List ConsoleField := []
  body    : String := ""
  digest? : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

def consoleFieldSpec : StructSpec := {
  name := "IxDE.Console.Field"
  fields := [
    { name := "key", ty := .string },
    { name := "val", ty := .string }
  ]
}

def consoleResponseSpec : StructSpec := {
  name := "IxDE.Console.Response"
  fields := [
    { name := "command", ty := .string },
    { name := "ok", ty := .bool },
    { name := "summary", ty := .string, default? := some (.string "") },
    { name := "fields", ty := .list (.named "IxDE.Console.Field"),
      default? := some (.list (.named "IxDE.Console.Field") []) },
    { name := "body", ty := .string, default? := some (.string "") },
    { name := "digest", ty := .option .address, default? := some (.option .address none) }
  ]
}

/-- Schema environment for ergonomic `.ixon` console output (ZERO JSON!). -/
def consoleSchemaEnv : SchemaEnv :=
  SchemaEnv.empty
    |>.addStruct consoleFieldSpec
    |>.addStruct consoleResponseSpec

namespace ConsoleResponse

def toDataVal (r : ConsoleResponse) : DataVal :=
  let fsVal := DataVal.list (.named "IxDE.Console.Field") <|
    r.fields.map fun f =>
      .structVal "IxDE.Console.Field" [("key", .string f.key), ("val", .string f.val)]
  let dVal := DataVal.option .address (r.digest?.map DataVal.address)
  .structVal "IxDE.Console.Response" [
    ("command", .string r.command),
    ("ok", .bool r.ok),
    ("summary", .string r.summary),
    ("fields", fsVal),
    ("body", .string r.body),
    ("digest", dVal)
  ]

/-- Render as parseable ergonomic `.ixon` text via `IxDE.IxonData.printDocument` (ZERO JSON!). -/
def renderIxon (r : ConsoleResponse) (omitDefaults : Bool := true) : String :=
  printDocument consoleSchemaEnv (.named "IxDE.Console.Response") r.toDataVal
    { includeSchemaHeader := true, omitDefaults }

/-- Encode as canonical binary `E9 0F` (`toolReport`) wire bytes (ZERO JSON!). -/
def encodeWire (r : ConsoleResponse) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let encF (f : ConsoleField) : List UInt8 := encGitStr f.key ++ encGitStr f.val
  let bs : List UInt8 :=
    encGitTagHeader .toolReport ver ++
    encGitStr r.command ++
    encBool r.ok ++
    encGitStr r.summary ++
    encGitList encF r.fields ++
    encGitStr r.body ++
    encOpt encAddr64 r.digest?
  ByteArray.mk bs.toArray

/-- Fail-closed decoder for canonical binary `E9 0F` (`toolReport`) `ConsoleResponse` bytes. -/
def decodeWire (bytes : ByteArray) : Except String ConsoleResponse := do
  let body ← stripGitTagHeader .toolReport bytes
  let decF (bs : List UInt8) : Option (ConsoleField × List UInt8) := do
    let (k, r1) ← decGitStr bs
    let (v, r2) ← decGitStr r1
    return ({ key := k, val := v }, r2)
  requireNoTrailing "consoleResponse" (do
    let (command, r1) ← decGitStr body
    let (ok, r2) ← decBool r1
    let (summary, r3) ← decGitStr r2
    let (fields, r4) ← decGitList decF r3
    let (bodyStr, r5) ← decGitStr r4
    let (digest?, r6) ← decOpt decAddr64 r5
    return ({ command, ok, summary, fields, body := bodyStr, digest? }, r6))

end ConsoleResponse

/-! ## 3. Closed-Registry State & Pure/IO Dispatchers -/

/-- Snapshot of local console context spanning Wiki, Issues, Reviews, AgentM/TraceCert, Infra & Ixsy. -/
structure ConsoleContext where
  projectName    : String := "ix-0.7"
  pinnedEnvRoot  : Address := Address.zero
  envIndex       : PinnedEnvIndex := { envRoot := Address.zero, constants := [] }
  renderContext  : RenderContext := { envRoot := Address.zero, ixnsRoot := Address.zero, metadataDigest := Address.zero }
  wikiRepo       : WikiRepoState := WikiRepoState.empty
  issueRepo      : IssueRepoState := IssueRepoState.empty
  witnessStore   : WitnessStore := WitnessStore.empty
  reviews        : List FoldedReview := []
  reviewDiffs    : List (Address × SemanticReviewDiff) := []
  budgetAccount  : BudgetAccount := BudgetAccount.init Meter.zero
  cover?         : Option ProgressiveCover := none
  fleets         : List InfraFleetSpec := []
  skuSnapshot?   : Option SkuSnapshot := none
  ixsyObjects    : List (String × IxsyObject) := []

/-- True iff `id` is a live `ixde-server` RPC command (requiring a `ServerHandle` or `--socket`). -/
def ClosedCommandId.isServerRpc : ClosedCommandId → Bool
  | .serverPing | .serverStatus | .serverLanes | .serverHelp | .serverWarm
  | .frontCreate | .frontList | .frontStatus | .frontAgentRegister | .frontAgentUpdate | .frontMerge
  | .frontPolicy | .frontAsk | .frontApprovals | .frontApprove | .frontReject | .frontDashboard | .specAudit
  | .storePut | .storeDecls | .storeDiff | .storeUndo | .storeResolve
  | .devCompile | .devTest
  | .laneNew | .laneFork | .laneDelegate | .laneFinish | .laneRead | .laneWrite | .laneSubmit
  | .inboxSend | .inboxRead | .inboxAck
  | .capStatus | .capInit | .capCoreSplit | .capCoreMerge | .capBenchActivate | .capBenchDeactivate
  | .capGpuCheck | .capLeaseMint | .capLeaseReturn | .capLeaseRevoke | .capTick | .capCrash
  | .mailRequest | .mailOffer | .mailRead | .mailClaim
  | .sipStatus | .sipRegister | .sipVerify
  | .milestoneStatus | .milestoneSeal | .milestoneSync | .milestoneVerify
  | .dogfoodImport => true
  | _ => false

/-- Parse a decimal `Nat` OR a `0x`/`0X`-prefixed hexadecimal bitmask (pure, total). -/
def parseNatOrHex? (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.startsWith "0x" || t.startsWith "0X" then
    let hexPart := (t.drop 2).toString
    if hexPart.isEmpty then none
    else
      hexPart.toList.foldlM (init := (0 : Nat)) fun acc c =>
        if '0' ≤ c && c ≤ '9' then some (acc * 16 + (c.toNat - '0'.toNat))
        else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
        else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
        else none
  else
    t.toNat?

private def parseMailReadArgs (addr? : Option String) (unread : Bool) :
    List String → Except String RpcOp
  | [] => .ok (.capMailRead addr? unread)
  | "--addr" :: a :: rest => parseMailReadArgs (some a) unread rest
  | "--unread" :: rest => parseMailReadArgs addr? true rest
  | bad :: _ =>
    .error s!"mail.read: invalid argument '{bad}' (usage: mail.read [--addr <addr>] [--unread])"

private def parseMilestoneSyncFlags (mid : Nat) (gitDir? : Option String) (incCache : Bool) :
    List String → Except String RpcOp
  | [] => .ok (.milestoneSync mid gitDir? incCache)
  | "--git-dir" :: p :: rest => parseMilestoneSyncFlags mid (some p) incCache rest
  | "--no-cache" :: rest => parseMilestoneSyncFlags mid gitDir? false rest
  | bad :: _ =>
    .error s!"milestone.sync: invalid argument '{bad}' (usage: milestone.sync <milestoneId> [--git-dir <path>] [--no-cache])"

private def parseOptFlag (flag : String) : List String → Option String
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseOptFlag flag (v :: rest)
  | [_] => none

private def splitAfterDashDash : List String → List String × List String
  | [] => ([], [])
  | "--" :: rest => ([], rest)
  | x :: rest =>
    let (pre, post) := splitAfterDashDash rest
    (x :: pre, post)

/-- Single-source pure parser mapping closed-registry server commands + CLI arguments to `RpcOp`
    (shared by both in-process `dispatchWithServer` and Unix-socket `IxDE.Console.Cli`). -/
def parseServerConsoleOp (id : ClosedCommandId) (args : List String) : Except String RpcOp :=
  match id with
  | .serverPing => .ok .ping
  | .serverLanes => .ok .listLanes
  | .serverHelp => .ok (.help false args.head?)
  | .serverWarm => .ok .warmEnvStats
  | .serverStatus =>
    match args with
    | [laneId] => .ok (.status laneId)
    | _ => .error "usage: server.status <lane-id>"
  | .frontCreate =>
    match args with
    | fid :: owner :: goal :: rest =>
      .ok (.frontCreate fid owner goal (parseOptFlag "--parent" rest))
    | _ => .error "usage: front.create <front-id> <owner> <goal> [--parent <parent-front>]"
  | .frontList => .ok .frontList
  | .frontStatus =>
    match args with
    | [fid] => .ok (.frontStatus fid)
    | _ => .error "usage: front.status <front-id>"
  | .frontAgentRegister =>
    match args with
    | [fid, ag, part, task] => .ok (.frontAgentRegister fid ag part task)
    | [fid, ag, part] => .ok (.frontAgentRegister fid ag part "")
    | _ => .error "usage: front.agent.register <front-id> <agent> <participant> [<task>]"
  | .frontAgentUpdate =>
    match args with
    | [fid, ag, st, act] => .ok (.frontAgentUpdate fid ag st act)
    | _ => .error "usage: front.agent.update <front-id> <agent> <status> <activity>"
  | .frontMerge =>
    match args with
    | [fid, ag] => .ok (.frontMergeAgent fid ag)
    | _ => .error "usage: front.merge <front-id> <agent>"
  | .frontPolicy =>
    match args with
    | [fid, pol] => .ok (.frontSetPolicy fid pol)
    | _ => .error "usage: front.policy <front-id> <require-owner|auto-questions|closed>"
  | .frontAsk =>
    match args with
    | [fid, ag, kind, body] => .ok (.frontAskAgent fid ag kind body)
    | _ => .error "usage: front.ask <front-id> <agent> <question|info|suggestion|request> <body>"
  | .frontApprovals =>
    let pendOnly := args.contains "--pending-only"
    let pos := args.filter (· != "--pending-only")
    .ok (.frontApprovals pos.head? pendOnly)
  | .frontApprove =>
    match args with
    | idStr :: rest =>
      match idStr.toNat? with
      | some id => .ok (.frontDecideApproval id true ((parseOptFlag "--note" rest).getD ""))
      | none => .error s!"front.approve: invalid interaction id '{idStr}'"
    | _ => .error "usage: front.approve <id> [--note <note>]"
  | .frontReject =>
    match args with
    | idStr :: rest =>
      match idStr.toNat? with
      | some id => .ok (.frontDecideApproval id false ((parseOptFlag "--note" rest).getD ""))
      | none => .error s!"front.reject: invalid interaction id '{idStr}'"
    | _ => .error "usage: front.reject <id> [--note <note>]"
  | .frontDashboard => .ok .frontDashboard
  | .specAudit =>
    match args with
    | [ws, decl] => .ok (.specAudit ws decl)
    | _ => .error "usage: spec.audit <workspace> <declaration>"
  | .storePut =>
    match args with
    | ws :: sx :: rest => .ok (.storePutDecl ws sx ((parseOptFlag "--desc" rest).getD ""))
    | _ => .error "usage: store.put <workspace> <predecl-sexpr|@file> [--desc <desc>]"
  | .storeDecls =>
    match args with
    | [ws] => .ok (.storeListDecls ws)
    | _ => .error "usage: store.decls <workspace>"
  | .storeDiff =>
    match args with
    | [lws, rws] => .ok (.storeDiff lws rws)
    | _ => .error "usage: store.diff <left-ws> <right-ws>"
  | .storeUndo =>
    match args with
    | [ws] => .ok (.storeUndo ws)
    | _ => .error "usage: store.undo <workspace>"
  | .storeResolve =>
    match args with
    | [ws, sx] => .ok (.storeResolveConflict ws sx)
    | _ => .error "usage: store.resolve <workspace> <predecl-sexpr|@file>"
  | .devCompile =>
    match args with
    | tk :: tgt :: root :: rest =>
      let mode := (parseOptFlag "--mode" rest).getD "exe"
      let fe := (parseOptFlag "--frontend" rest).getD "native"
      .ok (.devCompile tk tgt root mode fe)
    | _ => .error "usage: dev.compile <workspace|lane-file|ixe> <target> <root> [--mode exe|ixsip] [--frontend native|ix|ixe]"
  | .devTest =>
    let (pre, runArgs) := splitAfterDashDash args
    match pre with
    | tk :: tgt :: root :: rest =>
      let mode := (parseOptFlag "--mode" rest).getD "exe"
      let fe := (parseOptFlag "--frontend" rest).getD "native"
      let exp? := parseOptFlag "--expect" rest
      .ok (.devTest tk tgt root mode fe runArgs exp?)
    | _ => .error "usage: dev.test <workspace|lane-file|ixe> <target> <root> [--mode exe|ixsip] [--frontend native|ix|ixe] [--expect <val>] [-- <args...>]"
  | .laneNew =>
    match args with
    | [lid] => .ok (.newLane lid)
    | _ => .error "usage: lane.new <lane-id>"
  | .laneFork =>
    match args with
    | [p, c] => .ok (.forkLane p c)
    | _ => .error "usage: lane.fork <parent-lane> <child-lane>"
  | .laneDelegate =>
    match args with
    | [lid, p, a] => .ok (.delegate lid p a)
    | _ => .error "usage: lane.delegate <lane-id> <participant> <agent>"
  | .laneFinish =>
    match args with
    | [lid] => .ok (.finishLane lid)
    | _ => .error "usage: lane.finish <lane-id>"
  | .laneRead =>
    match args with
    | [lid, rel] => .ok (.readFile lid rel)
    | _ => .error "usage: lane.read <lane-id> <relPath>"
  | .laneWrite =>
    match args with
    | [lid, rel, txt] => .ok (.writeFile lid rel txt none)
    | _ => .error "usage: lane.write <lane-id> <relPath> <contents|@file>"
  | .laneSubmit =>
    match args with
    | [lid] => .ok (.submitLane lid)
    | _ => .error "usage: lane.submit <lane-id>"
  | .inboxSend =>
    match args with
    | recp :: kind :: body :: rest =>
      .ok (.inboxSend recp kind body (parseOptFlag "--goal" rest)
            (parseOptFlag "--lane" rest) (parseOptFlag "--dedup" rest))
    | _ => .error "usage: inbox.send <recipient> <kind> <body> [--goal <g>] [--lane <l>] [--dedup <k>]"
  | .inboxRead =>
    let addr? := parseOptFlag "--address" args
    let after? := (parseOptFlag "--after" args).bind String.toNat?
    let lim := ((parseOptFlag "--limit" args).bind String.toNat?).getD 50
    .ok (.inboxRead addr? after? lim)
  | .inboxAck =>
    match args with
    | curStr :: rest =>
      match curStr.toNat? with
      | some cur => .ok (.inboxAck (parseOptFlag "--address" rest) cur)
      | none => .error s!"inbox.ack: invalid cursor '{curStr}'"
    | _ => .error "usage: inbox.ack <cursor> [--address <a>]"
  | .capStatus =>
    match args with
    | [] => .ok .capStatus
    | _ => .error "usage: cap.status"
  | .capInit =>
    match args with
    | [ncStr, hkStr, ngStr] =>
      match ncStr.toNat?, hkStr.toNat?, ngStr.toNat? with
      | some nc, some hk, some ng => .ok (.capInit nc hk ng)
      | _, _, _ => .error "cap.init: numCores, hkCount, and numGpus must be natural numbers"
    | _ => .error "usage: cap.init <numCores> <hkCount> <numGpus>"
  | .capCoreSplit =>
    match args with
    | [tidStr, maskStr] =>
      match tidStr.toNat?, parseNatOrHex? maskStr with
      | some tid, some mask => .ok (.capCoreSplit tid mask)
      | _, _ => .error s!"cap.core.split: invalid tokId '{tidStr}' or subMask '{maskStr}'"
    | _ => .error "usage: cap.core.split <tokId> <subMask|0xhex>"
  | .capCoreMerge =>
    match args with
    | [aStr, bStr] =>
      match aStr.toNat?, bStr.toNat? with
      | some idA, some idB => .ok (.capCoreMerge idA idB)
      | _, _ => .error s!"cap.core.merge: invalid token IDs '{aStr}' '{bStr}'"
    | _ => .error "usage: cap.core.merge <idA> <idB>"
  | .capBenchActivate =>
    match args with
    | [] => .ok (.capBenchActivate 0)
    | [maskStr] =>
      match parseNatOrHex? maskStr with
      | some mask => .ok (.capBenchActivate mask)
      | none => .error s!"cap.bench.activate: invalid exclusiveCoreMask '{maskStr}'"
    | _ => .error "usage: cap.bench.activate [exclusiveCoreMask|0xhex]"
  | .capBenchDeactivate =>
    match args with
    | [] => .ok .capBenchDeactivate
    | _ => .error "usage: cap.bench.deactivate"
  | .capGpuCheck =>
    match args with
    | [] => .ok (.capGpuCheck 0)
    | [gidStr] =>
      match gidStr.toNat? with
      | some gid => .ok (.capGpuCheck gid)
      | none => .error s!"cap.gpu.check: invalid gpuId '{gidStr}'"
    | _ => .error "usage: cap.gpu.check [gpuId]"
  | .capLeaseMint =>
    match args with
    | [borrower, res, ttlStr] =>
      match ttlStr.toNat? with
      | some ttl => .ok (.capLeaseMint borrower res ttl)
      | none => .error s!"cap.lease.mint: invalid ttl '{ttlStr}'"
    | _ => .error "usage: cap.lease.mint <borrower> <resource> <ttl>"
  | .capLeaseReturn =>
    match args with
    | [lidStr] =>
      match lidStr.toNat? with
      | some lid => .ok (.capLeaseReturn lid)
      | none => .error s!"cap.lease.return: invalid leaseId '{lidStr}'"
    | _ => .error "usage: cap.lease.return <leaseId>"
  | .capLeaseRevoke =>
    match args with
    | lidStr :: reasonParts =>
      match lidStr.toNat? with
      | some lid => .ok (.capLeaseRevoke lid (" ".intercalate reasonParts))
      | none => .error s!"cap.lease.revoke: invalid leaseId '{lidStr}'"
    | [] => .error "usage: cap.lease.revoke <leaseId> [reason...]"
  | .capTick =>
    match args with
    | [] => .ok (.capTick 1)
    | [dStr] =>
      match dStr.toNat? with
      | some d => .ok (.capTick d)
      | none => .error s!"cap.tick: invalid delta '{dStr}'"
    | _ => .error "usage: cap.tick [delta]"
  | .capCrash =>
    match args with
    | [agentAddr] => .ok (.capReclaimAgent agentAddr)
    | _ => .error "usage: cap.crash <agentAddr>"
  | .mailRequest =>
    match args with
    | toAddr :: res :: ttlStr :: reasonParts =>
      match ttlStr.toNat? with
      | some ttl =>
        if reasonParts.isEmpty then .error "usage: mail.request <toAddr> <resource> <ttl> <reason...>"
        else .ok (.capMailRequest toAddr res ttl (" ".intercalate reasonParts))
      | none => .error s!"mail.request: invalid ttl '{ttlStr}'"
    | _ => .error "usage: mail.request <toAddr> <resource> <ttl> <reason...>"
  | .mailOffer =>
    match args with
    | [borrower, res, ttlStr] =>
      match ttlStr.toNat? with
      | some ttl => .ok (.capMailOffer borrower res ttl)
      | none => .error s!"mail.offer: invalid ttl '{ttlStr}'"
    | _ => .error "usage: mail.offer <borrower> <resource> <ttl>"
  | .mailRead =>
    parseMailReadArgs none false args
  | .mailClaim =>
    match args with
    | [midStr] =>
      match midStr.toNat? with
      | some mid => .ok (.capMailClaim mid)
      | none => .error s!"mail.claim: invalid mailId '{midStr}'"
    | _ => .error "usage: mail.claim <mailId>"
  | .sipStatus =>
    match args with
    | [] => .ok .sipStatus
    | _ => .error "usage: sip.status"
  | .sipRegister =>
    match args with
    | sid :: sk :: stgt :: ec :: nameParts =>
      if nameParts.isEmpty then
        .error "usage: sip.register <serviceId> <sourceKind> <sourceTarget> <entryConst> <displayName...>"
      else
        .ok (.sipRegister sid (" ".intercalate nameParts) sk stgt ec)
    | _ =>
      .error "usage: sip.register <serviceId> <sourceKind> <sourceTarget> <entryConst> <displayName...>"
  | .sipVerify =>
    match args with
    | [sid] => .ok (.sipVerify sid none)
    | [sid, "--expect", marker] => .ok (.sipVerify sid (some marker))
    | _ => .error "usage: sip.verify <serviceId> [--expect <marker>]"
  | .milestoneStatus =>
    match args with
    | [] => .ok (.milestoneStatus none)
    | ["--front", fid] => .ok (.milestoneStatus (some fid))
    | _ => .error "usage: milestone.status [--front <frontId>]"
  | .milestoneSeal =>
    match args with
    | [fid] => .ok (.milestoneSeal fid true)
    | [fid, "--allow-wip"] => .ok (.milestoneSeal fid false)
    | ["--allow-wip", fid] => .ok (.milestoneSeal fid false)
    | _ => .error "usage: milestone.seal <frontId> [--allow-wip]"
  | .milestoneSync =>
    match args with
    | midStr :: rest =>
      match midStr.toNat? with
      | some mid => parseMilestoneSyncFlags mid none true rest
      | none => .error s!"milestone.sync: invalid milestoneId '{midStr}'"
    | [] => .error "usage: milestone.sync <milestoneId> [--git-dir <path>] [--no-cache]"
  | .milestoneVerify =>
    match args with
    | [midStr] =>
      match midStr.toNat? with
      | some mid => .ok (.milestoneVerify mid none)
      | none => .error s!"milestone.verify: invalid milestoneId '{midStr}'"
    | [midStr, "--git-dir", p] =>
      match midStr.toNat? with
      | some mid => .ok (.milestoneVerify mid (some p))
      | none => .error s!"milestone.verify: invalid milestoneId '{midStr}'"
    | _ => .error "usage: milestone.verify <milestoneId> [--git-dir <path>]"
  | .dogfoodImport =>
    match args with
    | [lid, rp, dp] => .ok (.dogfoodImport lid rp dp)
    | _ => .error "usage: dogfood.import <laneId> <repoRelPath> <destRelPath>"
  | _ => .error "command is not a live ixde-server RPC command"

/-- Pure closed-registry console command dispatcher (non-server commands).
    Rejects ANY unregistered command name fail-closed! -/
def dispatchPure (ctx : ConsoleContext) (cmdName : String) (args : List String := []) :
    ConsoleContext × ConsoleResponse :=
  match lookupClosedCommand cmdName with
  | none =>
    (ctx, { command := cmdName, ok := false,
            summary := s!"UNKNOWN_COMMAND: '{cmdName}' is not in closed IxDE console registry" })
  | some spec =>
    if spec.id.isServerRpc then
      (ctx, { command := cmdName, ok := false,
              summary := s!"'{cmdName}' requires dispatchWithServer or --socket (live ixde-server)" })
    else
    match spec.id with
    | .serverPing | .serverStatus | .serverLanes | .serverHelp | .serverWarm
    | .frontCreate | .frontList | .frontStatus | .frontAgentRegister | .frontAgentUpdate | .frontMerge
    | .frontPolicy | .frontAsk | .frontApprovals | .frontApprove | .frontReject | .frontDashboard | .specAudit
    | .storePut | .storeDecls | .storeDiff | .storeUndo | .storeResolve
    | .devCompile | .devTest
    | .laneNew | .laneFork | .laneDelegate | .laneFinish | .laneRead | .laneWrite | .laneSubmit
    | .inboxSend | .inboxRead | .inboxAck
    | .capStatus | .capInit | .capCoreSplit | .capCoreMerge | .capBenchActivate | .capBenchDeactivate
    | .capGpuCheck | .capLeaseMint | .capLeaseReturn | .capLeaseRevoke | .capTick | .capCrash
    | .mailRequest | .mailOffer | .mailRead | .mailClaim
    | .sipStatus | .sipRegister | .sipVerify
    | .milestoneStatus | .milestoneSeal | .milestoneSync | .milestoneVerify
    | .dogfoodImport =>
      (ctx, { command := cmdName, ok := false,
              summary := s!"'{cmdName}' requires dispatchWithServer or --socket (live ixde-server)" })
    | .wikiList =>
      match ctx.wikiRepo.materializeAllPages with
      | .error e => (ctx, { command := cmdName, ok := false, summary := e })
      | .ok pages =>
        let fs := pages.map fun p => { key := p.pageId, val := s!"{p.slug} ({p.title})" }
        (ctx, { command := cmdName, ok := true, summary := s!"{pages.length} wiki page(s)", fields := fs })
    | .wikiRead =>
      match args with
      | [pageId] =>
        match ctx.wikiRepo.materializePage pageId with
        | .error e => (ctx, { command := cmdName, ok := false, summary := e })
        | .ok page =>
          (ctx, { command := cmdName, ok := true, summary := page.title,
                  fields := [{ key := "slug", val := page.slug },
                             { key := "citations", val := toString page.citations.length }],
                  body := page.versoSource })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: wiki.read <page-id>" })
    | .wikiBacklinks =>
      match ctx.wikiRepo.materializeAllPages with
      | .error e => (ctx, { command := cmdName, ok := false, summary := e })
      | .ok pages =>
        let g := buildBacklinkGraph pages
        match args with
        | [slug] =>
          let edges := g.backlinksFor slug
          let fs := edges.map fun e => { key := e.fromSlug, val := reprStr e.kind }
          (ctx, { command := cmdName, ok := true, summary := s!"{edges.length} backlink(s) for {slug}", fields := fs })
        | _ =>
          let fs := g.byTargetSlug.map fun (s, es) => { key := s, val := toString es.length }
          (ctx, { command := cmdName, ok := true, summary := s!"{g.byTargetSlug.length} target(s)", fields := fs })
    | .wikiPlans =>
      match ctx.wikiRepo.materializeAllPages with
      | .error e => (ctx, { command := cmdName, ok := false, summary := e })
      | .ok pages =>
        let g := buildBacklinkGraph pages
        let plansIxon := generatePlansIxon ctx.pinnedEnvRoot pages g
        (ctx, { command := cmdName, ok := true, summary := "/plans.ixon generated (ZERO JSON)",
                body := plansIxon, digest? := some (Address.b2m16Pure plansIxon.toUTF8) })
    | .wikiLlms =>
      match ctx.wikiRepo.materializeAllPages with
      | .error e => (ctx, { command := cmdName, ok := false, summary := e })
      | .ok pages =>
        let g := buildBacklinkGraph pages
        let txt := generateLlmsTxt ctx.projectName ctx.pinnedEnvRoot pages g
        (ctx, { command := cmdName, ok := true, summary := "/llms.txt generated",
                body := txt, digest? := some (Address.b2m16Pure txt.toUTF8) })
    | .wikiPromote =>
      match args with
      | [pageId] =>
        match ctx.wikiRepo.wikiPromote pageId ctx.pinnedEnvRoot ctx.envIndex with
        | .error e => (ctx, { command := cmdName, ok := false, summary := e })
        | .ok (repo', doc) =>
          ({ ctx with wikiRepo := repo' },
           { command := cmdName, ok := true, summary := s!"promoted copy-only to {doc.path}",
             fields := [{ key := "path", val := doc.path }, { key := "sourcePageId", val := doc.sourcePageId }],
             body := doc.markdown, digest? := some doc.contentDigest })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: wiki.promote <page-id>" })
    | .issueList =>
      let fs := ctx.issueRepo.issues.map fun (iid, ops) =>
        match foldIssueOps ctx.witnessStore iid ops with
        | .ok f => { key := hex128OfAddr iid, val := s!"[{f.status.render}] {f.title}" }
        | .error e => { key := hex128OfAddr iid, val := s!"error: {e}" }
      (ctx, { command := cmdName, ok := true, summary := s!"{fs.length} issue(s)", fields := fs })
    | .issueShow =>
      match args with
      | [hexId] =>
        match decodeHex128? hexId with
        | none => (ctx, { command := cmdName, ok := false, summary := "invalid 128-hex issue ID" })
        | some iid =>
          match ctx.issueRepo.opsFor iid with
          | none => (ctx, { command := cmdName, ok := false, summary := "issue not found" })
          | some ops =>
            match foldIssueOps ctx.witnessStore iid ops with
            | .error e => (ctx, { command := cmdName, ok := false, summary := e })
            | .ok f =>
              (ctx, { command := cmdName, ok := true, summary := f.title,
                      fields := [{ key := "status", val := f.status.render },
                                 { key := "witnesses", val := toString f.witnesses.length },
                                 { key := "comments", val := toString f.comments.length }],
                      body := f.body, digest? := some iid })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: issue.show <128-hex-id>" })
    | .reviewShow =>
      match args with
      | [hexId] =>
        match decodeHex128? hexId with
        | none => (ctx, { command := cmdName, ok := false, summary := "invalid 128-hex review ID" })
        | some rid =>
          match ctx.reviews.find? (·.reviewId == rid) with
          | none => (ctx, { command := cmdName, ok := false, summary := "review not found" })
          | some rev =>
            (ctx, { command := cmdName, ok := true, summary := s!"lane={rev.targetLane} verdict={rev.verdict.render}",
                    fields := [{ key := "approvals", val := ",".intercalate rev.approvals },
                               { key := "records", val := toString rev.records.length }],
                    digest? := some rid })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: review.show <128-hex-id>" })
    | .reviewDiff =>
      match args with
      | [hexId] =>
        match decodeHex128? hexId with
        | none => (ctx, { command := cmdName, ok := false, summary := "invalid 128-hex review ID" })
        | some rid =>
          match ctx.reviewDiffs.find? (·.1 == rid) with
          | none => (ctx, { command := cmdName, ok := false, summary := "semantic diff not found" })
          | some (_, d) =>
            (ctx, { command := cmdName, ok := true, summary := d.mergeClass.render,
                    fields := [{ key := "conflicts", val := toString d.conflictNames.length },
                               { key := "renames", val := toString d.renames.length }],
                    digest? := some d.leftRev.commitId })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: review.diff <128-hex-id>" })
    | .agentBudget =>
      let acct := ctx.budgetAccount
      let stopReady := acct.admitControlOp (acct.maxInboxDepth + 1) .stop
      (ctx, { command := cmdName, ok := true,
              summary := s!"remaining_cloud_cents={acct.remainingCloudCents}",
              fields := [{ key := "grant_cloud_cents", val := toString acct.grant.cloudCents },
                         { key := "charged_cloud_cents", val := toString acct.charged.cloudCents },
                         { key := "reserved_cloud_cents", val := toString acct.reserved.cloudCents },
                         { key := "stop_lane_ready", val := toString stopReady }] })
    | .agentCover =>
      match ctx.cover? with
      | none => (ctx, { command := cmdName, ok := false, summary := "no active progressive cover" })
      | some cov =>
        (ctx, { command := cmdName, ok := true,
                summary := s!"a={cov.ackedLen} <= p={cov.provedLen} <= c={cov.committedLen}",
                fields := [{ key := "acked", val := toString cov.ackedLen },
                           { key := "proved", val := toString cov.provedLen },
                           { key := "committed", val := toString cov.committedLen },
                           { key := "complete", val := toString cov.isComplete }],
                digest? := some cov.logChainDigest })
    | .infraPlan =>
      match ctx.skuSnapshot?, ctx.fleets with
      | some sku, f :: _ =>
        let (_, report) := dryRunPlan sku [] (ensureFleetPlan f "dryrun-token")
        (ctx, { command := cmdName, ok := true,
                summary := s!"worstCaseCents={report.totalWorstCaseCents}",
                fields := [{ key := "fleet", val := f.name },
                           { key := "diffs", val := toString report.diffs.length }] })
      | _, _ => (ctx, { command := cmdName, ok := false, summary := "no SkuSnapshot or InfraFleetSpec configured" })
    | .infraStatus =>
      let rem := ctx.budgetAccount.remainingCloudCents
      let fs := ctx.fleets.map fun f => { key := f.name, val := s!"{f.region}/{f.instanceFamily} ttl={f.leaseTtlSeconds}s" }
      (ctx, { command := cmdName, ok := true,
              summary := s!"{ctx.fleets.length} fleet(s), remaining_cents={rem}", fields := fs })
    | .ixsyView =>
      match args with
      | [key] =>
        match ctx.ixsyObjects.find? (·.1 == key) with
        | none => (ctx, { command := cmdName, ok := false, summary := s!"ixsy object '{key}' not found" })
        | some (_, obj) =>
          match renderIxsy ctx.renderContext obj with
          | .error e => (ctx, { command := cmdName, ok := false, summary := e })
          | .ok rendered =>
            (ctx, { command := cmdName, ok := true, summary := rendered.tagLabel,
                    fields := [{ key := "contextDigest", val := hex128OfAddr rendered.contextDigest }],
                    body := rendered.text, digest? := some rendered.objectAddr })
      | _ => (ctx, { command := cmdName, ok := false, summary := "usage: ixsy.view <object-key>" })
    | .webPreview =>
      -- P2-10: Never silently fall back to fleet status HTML on wiki lookup/render errors or bad args!
      let previewRes : Except (Nat × String × String) String := match args with
        | ["fleet"] =>
          .ok (renderFleetStatusHtml ctx.fleets ctx.budgetAccount.remainingCloudCents true)
        | ["wiki", pageId] =>
          match ctx.wikiRepo.materializeAllPages, ctx.wikiRepo.materializePage pageId with
          | .ok pages, .ok page =>
            match buildBacklinkGraphChecked pages with
            | .ok graph => .ok (renderWikiPageHtml page ctx.pinnedEnvRoot graph)
            | .error err => .error (500, "Wiki Backlink Error", err)
          | .error err, _ => .error (500, "Wiki Materialization Error", err)
          | _, .error err => .error (404, "Wiki Page Not Found", err)
        | _ =>
          .error (400, "Invalid Preview Target", "usage: web.preview fleet | web.preview wiki <page-id>")
      match previewRes with
      | .ok html =>
        match renderHttpProjection LOOPBACK_BIND_HOST .get html with
        | .error e => (ctx, { command := cmdName, ok := false, summary := e })
        | .ok httpResp =>
          (ctx, { command := cmdName, ok := true, summary := s!"HTTP {httpResp.statusCode} ({STRICT_CSP_HEADER})",
                  fields := [{ key := "bindHost", val := httpResp.bindHost },
                             { key := "csp", val := STRICT_CSP_HEADER }],
                  body := httpResp.body })
      | .error (statusCode, title, detail) =>
        let errHtml := renderErrorHtml statusCode title detail
        match renderHttpProjectionWithStatus LOOPBACK_BIND_HOST .get statusCode errHtml with
        | .error e => (ctx, { command := cmdName, ok := false, summary := e })
        | .ok httpResp =>
          (ctx, { command := cmdName, ok := false,
                  summary := s!"HTTP {httpResp.statusCode} {title}: {detail}",
                  fields := [{ key := "bindHost", val := httpResp.bindHost },
                             { key := "statusCode", val := toString httpResp.statusCode },
                             { key := "csp", val := STRICT_CSP_HEADER }],
                  body := httpResp.body })

/-- Full closed-registry dispatcher combining live `IxDE.Server.Dispatcher.ServerHandle`
    (`server.*`, `front.*`, `store.*`, `dev.*`, `lane.*`, `inbox.*`) with `dispatchPure`
    for all Wiki/Issues/AgentM/Infra/Ixsy/Web commands! -/
def dispatchWithServer (srv : ServerHandle) (authToken? : Option String)
    (ctx : ConsoleContext) (cmdName : String) (args : List String := []) :
    IO (ConsoleContext × ConsoleResponse) := do
  match lookupClosedCommand cmdName with
  | none =>
    return (ctx, { command := cmdName, ok := false,
                   summary := s!"UNKNOWN_COMMAND: '{cmdName}' is not in closed IxDE console registry" })
  | some spec =>
    if spec.id.isServerRpc then
      match parseServerConsoleOp spec.id args with
      | .error usageMsg =>
        return (ctx, { command := cmdName, ok := false, summary := usageMsg })
      | .ok op =>
        let resp ← srv.dispatch { requestId := 1, authToken?, op }
        let fs := resp.payload.fields.map fun f => { key := f.key, val := f.val }
        return (ctx, {
          command := cmdName
          ok := resp.ok
          summary := if resp.ok then resp.payload.summary
                     else match resp.error? with | some e => e.message | none => "rpc error"
          fields := fs
          body := "\n".intercalate resp.payload.items
          digest? := resp.payload.digest?
        })
    else
      return dispatchPure ctx cmdName args

/-! ## 4. Machine-Checked Closed-Registry Theorem (Standard Axioms Only) -/

/-- Any command name not present in the closed `consoleRegistry` fails closed with `ok = false`! -/
theorem dispatchPure_rejects_unregistered (ctx : ConsoleContext) (cmdName : String)
    (args : List String) (hmiss : lookupClosedCommand cmdName = none) :
    (dispatchPure ctx cmdName args).2.ok = false := by
  simp [dispatchPure, hmiss]

theorem consoleResponse_wire_rejects_dev_version :
    (ConsoleResponse.decodeWire (ByteArray.mk #[0xE9, 0x0F, 0xFF, 0x00])).isOk = false := by
  decide

end IxDE.Console.Repl
