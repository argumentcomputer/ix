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
  | wiki
  | issues
  | agent
  | infra
  | ixsy
  | web
  deriving BEq, DecidableEq, Repr, Inhabited

def ConsoleSubsystem.render : ConsoleSubsystem → String
  | .server => "server"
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
  { id := .serverPing,    name := "server.ping",    subsystem := .server, summary := "Ping ixde-server over IxON v6 RPC." },
  { id := .serverStatus,  name := "server.status",  subsystem := .server, summary := "Query lane status via ixde-server." },
  { id := .serverLanes,   name := "server.lanes",   subsystem := .server, summary := "List all lanes via ixde-server." },
  { id := .serverHelp,    name := "server.help",    subsystem := .server, summary := "Render ixde-server Help registry." },
  { id := .wikiList,      name := "wiki.list",      subsystem := .wiki,   summary := "List materialized wiki pages." },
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

/-- Pure closed-registry console command dispatcher (non-server commands).
    Rejects ANY unregistered command name fail-closed! -/
def dispatchPure (ctx : ConsoleContext) (cmdName : String) (args : List String := []) :
    ConsoleContext × ConsoleResponse :=
  match lookupClosedCommand cmdName with
  | none =>
    (ctx, { command := cmdName, ok := false,
            summary := s!"UNKNOWN_COMMAND: '{cmdName}' is not in closed IxDE console registry" })
  | some spec =>
    match spec.id with
    | .serverPing | .serverStatus | .serverLanes | .serverHelp =>
      (ctx, { command := cmdName, ok := false,
              summary := "server.* commands require dispatchWithServer (live ServerHandle)" })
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
    (`server.*`) with `dispatchPure` for all Wiki/Issues/AgentM/Infra/Ixsy/Web commands! -/
def dispatchWithServer (srv : ServerHandle) (authToken? : Option String)
    (ctx : ConsoleContext) (cmdName : String) (args : List String := []) :
    IO (ConsoleContext × ConsoleResponse) := do
  match lookupClosedCommand cmdName with
  | none =>
    return (ctx, { command := cmdName, ok := false,
                   summary := s!"UNKNOWN_COMMAND: '{cmdName}' is not in closed IxDE console registry" })
  | some spec =>
    let runRpc (op : RpcOp) : IO (ConsoleContext × ConsoleResponse) := do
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
    match spec.id with
    | .serverPing   => runRpc .ping
    | .serverLanes  => runRpc .listLanes
    | .serverHelp   => runRpc (.help false args.head?)
    | .serverStatus =>
      match args with
      | [laneId] => runRpc (.status laneId)
      | _ => return (ctx, { command := cmdName, ok := false, summary := "usage: server.status <lane-id>" })
    | _ => return dispatchPure ctx cmdName args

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
