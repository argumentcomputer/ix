import IxDE.Server.Unix
import IxDE.Server.Journal
import IxDE.Server.Proto
import IxDE.Server.Dispatcher
import IxDE.Console.Html

/-!
# `IxDE.Console.Web` — Live `127.0.0.1` Strict-CSP Read-Only Audit & Fronts Web Server (Phase 2)

Serves a live, strictly read-only, loopback-only (`127.0.0.1`) HTML projection backed directly
by a running `ixde-server` over its `0o600` `AF_UNIX` binary `IxON v6` socket (ZERO JSON,
ZERO inline `<script>`, ZERO external resources):

Routes:
- `GET /` or `GET /fronts` — Team-visible Fronts Dashboard + pending owner approval queue
- `GET /resources` — Hardware resource capabilities (`CoreSetCap`, `BenchCap`, `GpuExclusiveCap`), revocable leases & capability mail
- `GET /convergence` — Self-hosting SIP convergence tracker & certified milestones (`F8 03` + `CertiWHIR` `F9 04` + PQ `IxNS` `EA 07` + 3B Git-Diet)
- `GET /front/<frontId>` — Front detail: active disjoint agents, approval log, clickable Store decls
- `GET /spec/<workspace>/<declName>` — WYSIWYS `Ixsy` Rule R1 + elaborated `IxON v6` spec & axiom audit
- `GET /static/ixde.css` — Built-in stylesheet (`style-src 'self'`)
- Any `POST`/`PUT`/`DELETE`/`PATCH` — unconditionally rejected `405 Method Not Allowed`

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Console.Web

open IxDE.Server.Unix
open IxDE.Server.Journal
open IxDE.Server.Proto
open IxDE.Server.Dispatcher
open IxDE.Console.Html

/-! ## Section 1: Parsing Helpers Over Structured `RpcResponse` Fields -/

private def fieldOf (r : RpcResponse) (k : String) : String :=
  match r.payload.fields.find? (·.key == k) with
  | some f => f.val
  | none   => ""

private def natFieldOf (r : RpcResponse) (k : String) : Nat :=
  (fieldOf r k).toNat?.getD 0

private def splitCsvNonEmpty (s : String) : List String :=
  (s.splitOn ",").filter (!·.isEmpty)

private def extractKvToken (line key : String) : String :=
  match line.splitOn key with
  | _ :: rest :: _ =>
    String.ofList (rest.toList.takeWhile fun c => c != ' ' && c != '\n' && c != '\r')
  | _ => ""

private def extractBracketValue (line key : String) : String :=
  match line.splitOn key with
  | _ :: rest :: _ =>
    String.ofList (rest.toList.takeWhile fun c => c != ']')
  | _ => ""

private def extractTailAfter (line key : String) : String :=
  match line.splitOn key with
  | _ :: rest :: _ => rest
  | _ => ""

/-- Parse one `frontDashboard` summary line into a `FrontSummaryView`. -/
def parseDashboardLine (line : String) : FrontSummaryView :=
  let fid := String.ofList (line.toList.takeWhile (· != ' '))
  let state := extractBracketValue line "["
  let owner := extractKvToken line "owner="
  let pol := extractKvToken line "policy="
  let pend := (extractKvToken line "pending=").toNat?.getD 0
  let decls := (extractKvToken line "decls=").toNat?.getD 0
  let confs := (extractKvToken line "conflicts=").toNat?.getD 0
  let agents := extractBracketValue line "agents=["
  let goal := extractTailAfter line "goal="
  { frontId := fid, owner, goal, state, approvalPolicy := pol,
    pendingApprovals := pend, declCount := decls, conflictCount := confs,
    agentsSummary := agents }

/-- Parse one `storeListDecls` item line into a `StoreDeclItemView`. -/
def parseStoreDeclLine (line : String) : StoreDeclItemView :=
  let parts := (line.splitOn " ").filter (!·.isEmpty)
  match parts with
  | "CONFLICT" :: nm :: rest =>
    { name := nm, status := "CONFLICT", hashShort := " ".intercalate rest, inConflict := true }
  | "resolved" :: nm :: hashStr :: _ =>
    { name := nm, status := "resolved", hashShort := hashStr, inConflict := false }
  | _ =>
    { name := line, status := "unknown", hashShort := "", inConflict := false }

/-! ## Section 2: Pure Route Classification & Live Socket Request Handler -/

inductive WebRoute where
  | dashboard
  | resources
  | convergence
  | frontDetail (frontId : String)
  | specAudit (workspace declName : String)
  | staticCss
  | notFound (path : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure route classifier for read-only loopback HTTP paths. -/
def classifyRoute (path : String) : WebRoute :=
  if path == "/" || path == "/fronts" then .dashboard
  else if path == "/resources" || path == "/resources/" then .resources
  else if path == "/convergence" || path == "/convergence/" then .convergence
  else if path == "/static/ixde.css" then .staticCss
  else
    let segs := (path.splitOn "/").filter (!·.isEmpty)
    match segs with
    | ["front", fid] => .frontDetail fid
    | ["spec", ws, declName] => .specAudit ws declName
    | _ => .notFound path

private def rpcCall (sockPath : System.FilePath) (tok? : Option String) (op : RpcOp) :
    IO (Except String RpcResponse) :=
  ServerHandle.callUnixRpc sockPath { requestId := 1, authToken? := tok?, op }

/-- Handle one decoded HTTP `(method, path)` against live `ixde-server` and return a strict-CSP
    `127.0.0.1` `HttpResponse`. Mutating methods (`POST`/`PUT`/`DELETE`/`PATCH`) ALWAYS return `405`! -/
def handleHttpRoute (sockPath : System.FilePath) (tok? : Option String)
    (method : HttpMethod) (path : String) : IO HttpResponse := do
  let mkStrictErr (code : Nat) (title detail : String) : HttpResponse :=
    { bindHost := LOOPBACK_BIND_HOST
      statusCode := code
      headers := strictReadOnlyHeaders
      body := if method == .head then "" else renderErrorHtml code title detail }
  if !method.isReadOnly then
    return mkStrictErr 405 "Method Not Allowed"
      "IxDE web console is strictly read-only (GET/HEAD only); use ixde-console CLI for mutations."
  match classifyRoute path with
  | .staticCss =>
    match renderCssProjection LOOPBACK_BIND_HOST method with
    | .ok resp => return resp
    | .error e => return mkStrictErr 500 "CSS Projection Error" e
  | .dashboard =>
    match ← rpcCall sockPath tok? .frontDashboard, ← rpcCall sockPath tok? (.frontApprovals none true) with
    | .ok dashResp, .ok appResp =>
      if !dashResp.ok then
        return mkStrictErr 500 "Dashboard Error" (dashResp.error?.map (·.message) |>.getD "rpc error")
      let fronts := dashResp.payload.items.map parseDashboardLine
      let pends := appResp.payload.items.map fun s => { summaryLine := s : ApprovalItemView }
      let html := renderFrontsDashboardHtml fronts pends
        (natFieldOf dashResp "store_decls") (natFieldOf dashResp "store_commits")
      match renderHttpProjection LOOPBACK_BIND_HOST method html with
      | .ok resp => return resp
      | .error e => return mkStrictErr 500 "Projection Error" e
    | .error e, _ => return mkStrictErr 500 "Server RPC Error" e
    | _, .error e => return mkStrictErr 500 "Server RPC Error" e
  | .resources =>
    match ← rpcCall sockPath tok? .capStatus with
    | .error e => return mkStrictErr 500 "Server RPC Error" e
    | .ok capResp =>
      if !capResp.ok then
        return mkStrictErr 500 "Resources Error" (capResp.error?.map (·.message) |>.getD "rpc error")
      let html := renderResourcesHtml capResp
      match renderHttpProjection LOOPBACK_BIND_HOST method html with
      | .ok resp => return resp
      | .error e => return mkStrictErr 500 "Projection Error" e
  | .convergence =>
    match ← rpcCall sockPath tok? .sipStatus, ← rpcCall sockPath tok? (.milestoneStatus none) with
    | .ok sipResp, .ok msResp =>
      if !sipResp.ok then
        return mkStrictErr 500 "Convergence Error" (sipResp.error?.map (·.message) |>.getD "rpc error")
      if !msResp.ok then
        return mkStrictErr 500 "Milestones Error" (msResp.error?.map (·.message) |>.getD "rpc error")
      let html := renderConvergenceHtml sipResp msResp
      match renderHttpProjection LOOPBACK_BIND_HOST method html with
      | .ok resp => return resp
      | .error e => return mkStrictErr 500 "Projection Error" e
    | .error e, _ => return mkStrictErr 500 "Server RPC Error" e
    | _, .error e => return mkStrictErr 500 "Server RPC Error" e
  | .frontDetail fid =>
    match ← rpcCall sockPath tok? (.frontStatus fid),
          ← rpcCall sockPath tok? (.frontApprovals (some fid) false),
          ← rpcCall sockPath tok? (.storeListDecls fid) with
    | .ok stResp, .ok appResp, .ok declResp =>
      if !stResp.ok then
        return mkStrictErr 404 "Front Not Found" (stResp.error?.map (·.message) |>.getD s!"front '{fid}' not found")
      let frontView : FrontSummaryView := {
        frontId := fieldOf stResp "front"
        owner := fieldOf stResp "owner"
        goal := fieldOf stResp "goal"
        state := fieldOf stResp "state"
        approvalPolicy := fieldOf stResp "approval_policy"
        pendingApprovals := natFieldOf stResp "pending_approvals"
        declCount := natFieldOf stResp "decls"
        conflictCount := natFieldOf stResp "conflicts"
        agentsSummary := ""
        lastBuild := fieldOf stResp "last_build"
        lastTest := fieldOf stResp "last_test"
      }
      let agents := stResp.payload.items.map fun s => { summaryLine := s : FrontAgentView }
      let approvals := appResp.payload.items.map fun s => { summaryLine := s : ApprovalItemView }
      let decls := if declResp.ok then declResp.payload.items.map parseStoreDeclLine else []
      let html := renderFrontDetailHtml frontView agents approvals decls
      match renderHttpProjection LOOPBACK_BIND_HOST method html with
      | .ok resp => return resp
      | .error e => return mkStrictErr 500 "Projection Error" e
    | .error e, _, _ => return mkStrictErr 500 "Server RPC Error" e
    | _, .error e, _ => return mkStrictErr 500 "Server RPC Error" e
    | _, _, .error e => return mkStrictErr 500 "Server RPC Error" e
  | .specAudit ws declName =>
    match ← rpcCall sockPath tok? (.specAudit ws declName) with
    | .error e => return mkStrictErr 500 "Server RPC Error" e
    | .ok resp =>
      if !resp.ok then
        return mkStrictErr 404 "Declaration Not Found"
          (resp.error?.map (·.message) |>.getD s!"'{declName}' not found in '{ws}'")
      let view : SpecAuditView := {
        workspace := fieldOf resp "workspace"
        declName := fieldOf resp "declaration"
        declKind := fieldOf resp "decl_kind"
        declHash := fieldOf resp "decl_hash"
        commitId := fieldOf resp "commit_id"
        renderContextDig := fieldOf resp "render_context_digest"
        inConflict := fieldOf resp "in_conflict" == "true"
        elabOk := fieldOf resp "elab_ok" == "true"
        elabError := fieldOf resp "elab_error"
        elaboratedKind := fieldOf resp "elaborated_kind"
        elaboratedType := fieldOf resp "elaborated_type"
        ixonConstAddr := fieldOf resp "ixon_const_addr"
        elabClaimDigest := fieldOf resp "elab_claim_digest"
        sorryStatus := fieldOf resp "sorry_status"
        standardAxiomsOnly := fieldOf resp "standard_axioms_only" == "true"
        axioms := splitCsvNonEmpty (fieldOf resp "axioms")
        dependencies := splitCsvNonEmpty (fieldOf resp "dependencies")
        dependents := splitCsvNonEmpty (fieldOf resp "dependents")
        ixsyPreDeclText := fieldOf resp "ixsy_text"
        surfaceLeanText := fieldOf resp "surface_lean"
      }
      let html := renderSpecAuditHtml view
      match renderHttpProjection LOOPBACK_BIND_HOST method html with
      | .ok resp => return resp
      | .error e => return mkStrictErr 500 "Projection Error" e
  | .notFound p =>
    return mkStrictErr 404 "Not Found" s!"unknown route '{p}'"

/-! ## Section 3: Live `127.0.0.1` Loopback HTTP Server Loop -/

/-- Run the strictly read-only, strict-CSP `127.0.0.1` loopback HTTP server backed by `ixde-server`.
    When `port = 0`, binds an ephemeral port and (if `portFile?` is given) writes it atomically. -/
def serveLoopbackWeb (sockPath : System.FilePath) (tok? : Option String)
    (port : UInt16 := 8070) (maxRequests? : Option Nat := none)
    (portFile? : Option System.FilePath := none) : IO UInt32 := do
  let (listenFd, actualPort) ← IxDE.Server.Unix.tcpListenLoopback port
  try
    if let some pf := portFile? then
      atomicWriteBytesDurable pf (s!"{actualPort}\n").toUTF8
    IO.eprintln s!"ixde-console web: listening on http://127.0.0.1:{actualPort}/ (read-only, strict CSP, zero JS)"
    let mut served : Nat := 0
    while (match maxRequests? with | some lim => decide (served < lim) | none => true) do
      let clientFd ← IxDE.Server.Unix.accept listenFd
      try
        IxDE.Server.Unix.setSocketTimeout clientFd 5000
        let rawReq ← IxDE.Server.Unix.readHttpRequest clientFd 16384
        let resp ← match String.fromUTF8? rawReq with
          | none =>
            pure {
              bindHost := LOOPBACK_BIND_HOST, statusCode := 400, headers := strictReadOnlyHeaders
              body := renderErrorHtml 400 "Bad Request" "invalid UTF-8 HTTP request"
            }
          | some reqStr =>
            match parseHttpRequestLine reqStr with
            | .error e =>
              pure {
                bindHost := LOOPBACK_BIND_HOST, statusCode := 400, headers := strictReadOnlyHeaders
                body := renderErrorHtml 400 "Bad Request" e
              }
            | .ok (method, path) =>
              handleHttpRoute sockPath tok? method path
        IxDE.Server.Unix.writeAll clientFd (serializeHttpResponse resp)
      catch _ =>
        pure ()
      finally
        IxDE.Server.Unix.close clientFd
      served := served + 1
    return 0
  finally
    IxDE.Server.Unix.close listenFd

/-! ## Section 4: Pure Route & HTTP Parser Soundness Theorems (Standard Axioms Only) -/

theorem classifyRoute_root :
    classifyRoute "/" = .dashboard := rfl

theorem classifyRoute_fronts :
    classifyRoute "/fronts" = .dashboard := rfl

theorem classifyRoute_resources :
    classifyRoute "/resources" = .resources := rfl

theorem classifyRoute_convergence :
    classifyRoute "/convergence" = .convergence := rfl

theorem classifyRoute_css :
    classifyRoute "/static/ixde.css" = .staticCss := rfl

#guard classifyRoute "/resources/" == .resources
#guard classifyRoute "/convergence/" == .convergence

#guard classifyRoute "/front/arith" == .frontDetail "arith"
#guard classifyRoute "/spec/arith/top" == .specAudit "arith" "top"
#guard (parseHttpRequestLine "GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n").toOption == some (.get, "/")
#guard (parseHttpRequestLine "POST /front/arith HTTP/1.1\r\n\r\n").toOption == some (.post, "/front/arith")

end IxDE.Console.Web
