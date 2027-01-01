import IxDE.AgentM.Wire
import IxDE.Wiki.Core
import IxDE.Issues.Core
import IxDE.Issues.Reviews
import IxDE.Infra.Spec
import IxDE.Infra.Machine
import IxDE.Server.Proto

/-!
# `IxDE.Console.Html` — Strict-CSP `127.0.0.1` Read-Only HTML Projection (ZERO Inline Scripts / ZERO JSON)

Implements the **IxDE 0.7 Gate G5** read-only local HTML console projection:
1. **Strict Security Headers & Loopback-Only Binding:**
   - Enforces `bindHost == "127.0.0.1"` (rejecting `0.0.0.0` or external interfaces fail-closed).
   - Enforces read-only HTTP methods (`GET` / `HEAD` only; rejects `POST`/`PUT`/`DELETE`/`PATCH`).
   - Emits exact **`Content-Security-Policy: default-src 'none'; style-src 'self'`** alongside
     `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY`, `Referrer-Policy: no-referrer`,
     and `Cache-Control: no-store`.
2. **Proved XSS-Safe HTML Escaping (`htmlEscape`):**
   - Escapes `&`, `<`, `>`, `"`, `'` across ALL untrusted wiki/issue/review/citation/fleet strings.
   - Kernel-proved **`htmlEscape_no_raw_angle_brackets`**: output NEVER contains raw `<`, `>`, `"`, or `'`.
3. **Read-Only Projection Views (Zero Inline `<script>`, Zero External Resources):**
   - `renderWikiPageHtml` (title, slug, labels, pinned `ixon://` citations, escaped body, backlinks)
   - `renderIssueHtml` (issue ID, status, acceptance spec, witnesses, escaped comments)
   - `renderReviewHtml` (review ID, Case A–D merge badge, PQ signature status, candidate-only banner, diff)
   - `renderFleetStatusHtml` (fleet IDs, region, family, lease TTL, `deletionPolicy`, cost, `Stop`-lane)

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Console.Html

open IxDE.AgentM.Wire
open IxDE.Wiki
open IxDE.Issues
open IxDE.Issues.Reviews
open IxDE.Infra
open IxDE.Server.Proto

/-! ## 1. Strict-CSP & Loopback-Only Read-Only HTTP Envelope -/

/-- Exact strict Content-Security-Policy header (zero inline scripts, zero external resources). -/
def STRICT_CSP_HEADER : String := "default-src 'none'; style-src 'self'"

/-- Mandatory loopback bind host for read-only local web projection. -/
def LOOPBACK_BIND_HOST : String := "127.0.0.1"

inductive HttpMethod where
  | get
  | head
  | post
  | put
  | delete
  | patch
  deriving BEq, DecidableEq, Repr, Inhabited

def HttpMethod.isReadOnly : HttpMethod → Bool
  | .get | .head => true
  | .post | .put | .delete | .patch => false

structure HttpHeader where
  name  : String
  value : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure HttpResponse where
  bindHost   : String
  statusCode : Nat
  headers    : List HttpHeader
  body       : String
  deriving BEq, DecidableEq, Repr, Inhabited

def strictReadOnlyHeaders : List HttpHeader := [
  { name := "Content-Type", value := "text/html; charset=utf-8" },
  { name := "Content-Security-Policy", value := STRICT_CSP_HEADER },
  { name := "X-Content-Type-Options", value := "nosniff" },
  { name := "X-Frame-Options", value := "DENY" },
  { name := "Referrer-Policy", value := "no-referrer" },
  { name := "Cache-Control", value := "no-store" }
]

/-- Wrap an HTML document in a strict-CSP `127.0.0.1` read-only `HttpResponse`.
    Fails closed if `bindHost ≠ "127.0.0.1"` OR if `method` is mutating! -/
def renderHttpProjection (bindHost : String) (method : HttpMethod) (htmlBody : String) :
    Except String HttpResponse :=
  if bindHost != LOOPBACK_BIND_HOST then
    .error s!"web projection: non-loopback bindHost '{bindHost}' refused (must be 127.0.0.1)"
  else if !method.isReadOnly then
    .error s!"web projection: mutating HTTP method {repr method} refused (read-only projection)"
  else
    .ok {
      bindHost := LOOPBACK_BIND_HOST
      statusCode := 200
      headers := strictReadOnlyHeaders
      body := if method == .head then "" else htmlBody
    }

/-! ## 2. Proved XSS-Safe HTML Escaper (`htmlEscape`) -/

def htmlEscapeChar (c : Char) : List Char :=
  if c == '&' then ['&', 'a', 'm', 'p', ';']
  else if c == '<' then ['&', 'l', 't', ';']
  else if c == '>' then ['&', 'g', 't', ';']
  else if c == '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if c == '\'' then ['&', '#', '3', '9', ';']
  else [c]

def htmlEscapeChars (cs : List Char) : List Char :=
  cs.flatMap htmlEscapeChar

/-- Escape all HTML special characters (`&`, `<`, `>`, `"`, `'`) in untrusted text. -/
def htmlEscape (s : String) : String :=
  String.ofList (htmlEscapeChars s.toList)

private theorem htmlEscapeChar_no_unsafe (c : Char) :
    '<' ∉ htmlEscapeChar c ∧ '>' ∉ htmlEscapeChar c ∧
    '"' ∉ htmlEscapeChar c ∧ '\'' ∉ htmlEscapeChar c := by
  unfold htmlEscapeChar
  by_cases h1 : c == '&'
  · simp [h1]
  · by_cases h2 : c == '<'
    · simp [h1, h2]
    · by_cases h3 : c == '>'
      · simp [h1, h2, h3]
      · by_cases h4 : c == '"'
        · simp [h1, h2, h3, h4]
        · by_cases h5 : c == '\''
          · simp [h1, h2, h3, h4, h5]
          · simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro heq; exact h2 (beq_iff_eq.mpr heq.symm)
            · intro heq; exact h3 (beq_iff_eq.mpr heq.symm)
            · intro heq; exact h4 (beq_iff_eq.mpr heq.symm)
            · intro heq; exact h5 (beq_iff_eq.mpr heq.symm)

/-- **XSS Escaping Soundness Theorem (`htmlEscape_no_raw_angle_brackets`):**
    For EVERY untrusted string `s`, `htmlEscape s` contains ZERO raw `<`, `>`, `"`, or `'`
    characters, preventing HTML tag or attribute injection! -/
theorem htmlEscape_no_raw_angle_brackets (s : String) :
    '<' ∉ (htmlEscape s).toList ∧
    '>' ∉ (htmlEscape s).toList ∧
    '"' ∉ (htmlEscape s).toList ∧
    '\'' ∉ (htmlEscape s).toList := by
  unfold htmlEscape htmlEscapeChars
  rw [String.toList_ofList]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro hmem
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hmem
    have hno := htmlEscapeChar_no_unsafe c
    first | exact hno.1 hc | exact hno.2.1 hc | exact hno.2.2.1 hc | exact hno.2.2.2 hc

/-! ## 3. Read-Only Projection Templates (Zero Inline `<script>`, Zero External Resources) -/

private def wrapHtmlDocument (pageTitle bodyHtml : String) : String :=
  "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n" ++
  "  <meta charset=\"utf-8\">\n" ++
  s!"  <title>{htmlEscape pageTitle} — IxDE 0.7</title>\n" ++
  "  <link rel=\"stylesheet\" href=\"/static/ixde.css\">\n" ++
  "</head>\n<body>\n<main>\n" ++
  bodyHtml ++
  "\n</main>\n</body>\n</html>\n"

/-- Render a read-only strict-CSP HTML view of a `MaterializedWikiPage` + backlinks + citations. -/
def renderWikiPageHtml (page : MaterializedWikiPage) (pinnedEnvRoot : Address)
    (graph : BacklinkGraph) : String :=
  let lblHtml :=
    if page.labels.isEmpty then "<em>none</em>"
    else " ".intercalate (page.labels.map fun l => s!"<span class=\"tag\">{htmlEscape l}</span>")
  let citItems := page.citations.map fun a =>
    s!"<li><code>ixon://{htmlEscape (hex128OfAddr a)}</code></li>"
  let blItems := (graph.backlinksFor page.slug).map fun e =>
    s!"<li>{htmlEscape e.fromSlug} (from {htmlEscape e.fromPageId})</li>"
  let body :=
    s!"<h1>{htmlEscape page.title}</h1>\n" ++
    s!"<p class=\"meta\">page: <code>{htmlEscape page.pageId}</code> | slug: <code>{htmlEscape page.slug}</code> | env_root: <code>{htmlEscape (hex128OfAddr pinnedEnvRoot)}</code></p>\n" ++
    s!"<p class=\"labels\">Labels: {lblHtml}</p>\n" ++
    s!"<article><pre>{htmlEscape page.versoSource}</pre></article>\n" ++
    s!"<section><h2>Pinned Citations ({page.citations.length})</h2><ul>" ++
      "".intercalate citItems ++ "</ul></section>\n" ++
    s!"<section><h2>Backlinks ({blItems.length})</h2><ul>" ++
      "".intercalate blItems ++ "</ul></section>"
  wrapHtmlDocument page.title body

/-- Render a read-only strict-CSP HTML view of a proof-gated `FoldedIssue`. -/
def renderIssueHtml (issue : FoldedIssue) : String :=
  let specLabel := match issue.acceptanceSpec with
    | .open_ => "open"
    | .requireWitness ks _ => s!"requireWitness({ks.length} kind(s))"
    | .requireTheoremWitness _ _ thm _ _ => s!"requireTheoremWitness({thm})"
  let witItems := issue.witnesses.map fun w =>
    s!"<li><code>{htmlEscape (reprStr w.kind)}</code> receipt=<code>{htmlEscape (hex128OfAddr w.receiptAddr)}</code> env=<code>{htmlEscape (hex128OfAddr w.targetEnvRoot)}</code></li>"
  let cmtItems := issue.comments.map fun c =>
    s!"<li><strong>{htmlEscape c.author}</strong> (ts={c.lamportTs}): {htmlEscape c.body}</li>"
  let body :=
    s!"<h1>Issue: {htmlEscape issue.title}</h1>\n" ++
    s!"<p class=\"meta\">id: <code>{htmlEscape (hex128OfAddr issue.issueId)}</code> | status: <strong>{htmlEscape issue.status.render}</strong> | spec: <code>{htmlEscape specLabel}</code></p>\n" ++
    s!"<article><pre>{htmlEscape issue.body}</pre></article>\n" ++
    s!"<section><h2>Witnesses ({issue.witnesses.length})</h2><ul>" ++ "".intercalate witItems ++ "</ul></section>\n" ++
    s!"<section><h2>Comments ({issue.comments.length})</h2><ul>" ++ "".intercalate cmtItems ++ "</ul></section>"
  wrapHtmlDocument s!"Issue {issue.title}" body

/-- Render a read-only strict-CSP HTML view of a semantic `FoldedReview` + optional Case A–D diff. -/
def renderReviewHtml (rev : FoldedReview) (diff? : Option SemanticReviewDiff := none) : String :=
  let classBadge := match diff? with
    | some d => htmlEscape d.mergeClass.render
    | none   => "unclassified"
  let conflictItems := match diff? with
    | some d => d.conflictNames.map fun nm => s!"<li><code>{htmlEscape nm}</code></li>"
    | none   => []
  let recItems := rev.records.map fun r =>
    let sigTag := if r.pqSignature.isSome then "PQ-signed" else "unsigned"
    s!"<li><strong>{htmlEscape r.reviewer}</strong> [{htmlEscape r.verdict.render}, {sigTag}]: {htmlEscape r.summary}</li>"
  let body :=
    s!"<h1>Review: {htmlEscape rev.targetLane}</h1>\n" ++
    s!"<p class=\"banner\">Candidate-Only Review (never grants authority)</p>\n" ++
    s!"<p class=\"meta\">id: <code>{htmlEscape (hex128OfAddr rev.reviewId)}</code> | verdict: <strong>{htmlEscape rev.verdict.render}</strong> | semantic: <code>{classBadge}</code></p>\n" ++
    s!"<section><h2>Conflicts ({conflictItems.length})</h2><ul>" ++ "".intercalate conflictItems ++ "</ul></section>\n" ++
    s!"<section><h2>Review Log ({rev.records.length})</h2><ul>" ++ "".intercalate recItems ++ "</ul></section>"
  wrapHtmlDocument s!"Review {rev.targetLane}" body

/-- Render a read-only strict-CSP HTML view of `IxDE.Infra` fleet status (ZERO secrets!). -/
def renderFleetStatusHtml (fleets : List InfraFleetSpec) (remainingBudgetCents : Nat)
    (stopLaneReady : Bool := true) : String :=
  let rows := fleets.map fun f =>
    let delLabel := match f.deletionPolicy with | .delete => "delete" | .orphan => "orphan"
    s!"<tr><td>{htmlEscape f.name}</td><td>{htmlEscape f.region}</td><td>{htmlEscape f.instanceFamily}</td><td>{f.leaseTtlSeconds}s</td><td>{delLabel}</td><td>{htmlEscape f.leaseId}</td></tr>"
  let body :=
    "<h1>IxDE 0.7 Infra Fleet Status</h1>\n" ++
    s!"<p class=\"meta\">remaining_budget_cents: <strong>{remainingBudgetCents}</strong> | stop_lane_ready: <strong>{stopLaneReady}</strong></p>\n" ++
    "<table><thead><tr><th>Fleet</th><th>Region</th><th>Family</th><th>TTL</th><th>Deletion</th><th>LeaseId</th></tr></thead><tbody>" ++
    "".intercalate rows ++ "</tbody></table>"
  wrapHtmlDocument "Infra Fleet Status" body

/-- Render a read-only strict-CSP HTML error page (escaped, zero inline scripts, `P2-10`). -/
def renderErrorHtml (statusCode : Nat) (title detail : String) : String :=
  let body :=
    s!"<h1>Error {statusCode}: {htmlEscape title}</h1>\n" ++
    s!"<p class=\"error\">{htmlEscape detail}</p>"
  wrapHtmlDocument s!"Error {statusCode}" body

/-- Wrap an HTML document in a strict-CSP `127.0.0.1` read-only `HttpResponse` with explicit status code.
    Fails closed if `bindHost ≠ "127.0.0.1"` OR if `method` is mutating! -/
def renderHttpProjectionWithStatus (bindHost : String) (method : HttpMethod)
    (statusCode : Nat) (htmlBody : String) : Except String HttpResponse :=
  if bindHost != LOOPBACK_BIND_HOST then
    .error s!"web projection: non-loopback bindHost '{bindHost}' refused (must be 127.0.0.1)"
  else if !method.isReadOnly then
    .error s!"web projection: mutating HTTP method {repr method} refused (read-only projection)"
  else
    .ok {
      bindHost := LOOPBACK_BIND_HOST
      statusCode
      headers := strictReadOnlyHeaders
      body := if method == .head then "" else htmlBody
    }

/-! ## 3b. Phase 2 Audit-First Fronts, Approval Queue & `Ixsy` Spec Navigator HTML Views -/

/-- Built-in static CSS served at `/static/ixde.css` under `style-src 'self'` (zero external URLs). -/
def IXDE_STATIC_CSS : String :=
  "body{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;background:#0d1117;color:#e6edf3;margin:0;padding:1.5rem;line-height:1.5}\n" ++
  "main{max-width:1120px;margin:0 auto}a{color:#58a6ff;text-decoration:none}a:hover{text-decoration:underline}\n" ++
  "h1,h2,h3{color:#f0f6fc;border-bottom:1px solid #30363d;padding-bottom:.3rem}\n" ++
  "nav{margin-bottom:1rem;font-size:.9rem;color:#8b949e}nav a{margin-right:1rem}\n" ++
  "table{width:100%;border-collapse:collapse;margin:1rem 0}th,td{border:1px solid #30363d;padding:.45rem .65rem;text-align:left;vertical-align:top}\n" ++
  "th{background:#161b22}pre{background:#161b22;border:1px solid #30363d;padding:.85rem;overflow-x:auto;border-radius:6px}\n" ++
  "code{background:#161b22;padding:.1rem .3rem;border-radius:4px}\n" ++
  ".badge-ok{display:inline-block;background:#1f6feb;color:#fff;padding:.15rem .5rem;border-radius:4px;font-weight:bold}\n" ++
  ".badge-good{display:inline-block;background:#238636;color:#fff;padding:.15rem .5rem;border-radius:4px;font-weight:bold}\n" ++
  ".badge-warn{display:inline-block;background:#9e6a03;color:#fff;padding:.15rem .5rem;border-radius:4px;font-weight:bold}\n" ++
  ".badge-bad{display:inline-block;background:#da3633;color:#fff;padding:.15rem .5rem;border-radius:4px;font-weight:bold}\n" ++
  ".meta{color:#8b949e;font-size:.9rem}.grid{display:grid;grid-template-columns:1fr 1fr;gap:1rem}\n"

structure FrontSummaryView where
  frontId          : String
  owner            : String
  goal             : String
  state            : String
  approvalPolicy   : String
  pendingApprovals : Nat
  declCount        : Nat
  conflictCount    : Nat
  agentsSummary    : String
  lastBuild        : String := ""
  lastTest         : String := ""
  deriving BEq, DecidableEq, Repr, Inhabited

structure FrontAgentView where
  summaryLine : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure ApprovalItemView where
  summaryLine : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure StoreDeclItemView where
  name       : String
  status     : String
  hashShort  : String
  inConflict : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

structure SpecAuditView where
  workspace          : String
  declName           : String
  declKind           : String
  declHash           : String
  commitId           : String
  renderContextDig   : String
  inConflict         : Bool := false
  elabOk             : Bool := false
  elabError          : String := ""
  elaboratedKind     : String := ""
  elaboratedType     : String := ""
  ixonConstAddr      : String := ""
  elabClaimDigest    : String := ""
  sorryStatus        : String := "unknown"
  standardAxiomsOnly : Bool := false
  axioms             : List String := []
  dependencies       : List String := []
  dependents         : List String := []
  ixsyPreDeclText    : String := ""
  surfaceLeanText    : String := ""
  deriving BEq, DecidableEq, Repr, Inhabited

private def phase2NavHtml : String :=
  "<nav><a href=\"/\">Fronts Dashboard</a> | <a href=\"/resources\">Resources &amp; Mail</a> | <a href=\"/convergence\">Convergence &amp; Milestones</a> | <span>IxDE 0.7 Strict-CSP Read-Only Audit Console (ZERO JS / ZERO JSON)</span></nav>\n"

/-- Render the Phase 2 live team-visible Fronts & Pending Approvals HTML dashboard. -/
def renderFrontsDashboardHtml (fronts : List FrontSummaryView)
    (pendingApprovals : List ApprovalItemView) (storeDecls storeCommits : Nat) : String :=
  let frontRows := fronts.map fun f =>
    let confBadge :=
      if f.conflictCount == 0 then "<span class=\"badge-good\">0</span>"
      else s!"<span class=\"badge-bad\">{f.conflictCount}</span>"
    let pendBadge :=
      if f.pendingApprovals == 0 then "0"
      else s!"<span class=\"badge-warn\">{f.pendingApprovals} pending</span>"
    s!"<tr><td><a href=\"/front/{htmlEscape f.frontId}\"><strong>{htmlEscape f.frontId}</strong></a></td>" ++
    s!"<td>{htmlEscape f.owner}</td>" ++
    s!"<td><code>{htmlEscape f.state}</code></td>" ++
    s!"<td><code>{htmlEscape f.approvalPolicy}</code></td>" ++
    s!"<td>{pendBadge}</td>" ++
    s!"<td>{f.declCount} ({confBadge} conflicts)</td>" ++
    s!"<td><code>{htmlEscape f.agentsSummary}</code></td>" ++
    s!"<td>{htmlEscape f.goal}</td></tr>"
  let pendItems :=
    if pendingApprovals.isEmpty then "<li><em>No pending teammate approvals.</em></li>"
    else "".intercalate (pendingApprovals.map fun p => s!"<li><code>{htmlEscape p.summaryLine}</code></li>")
  let body :=
    phase2NavHtml ++
    "<h1>IxDE 0.7 — Team Fronts &amp; Disjoint Agents Dashboard</h1>\n" ++
    s!"<p class=\"meta\">fronts: <strong>{fronts.length}</strong> | pending_approvals: <strong>{pendingApprovals.length}</strong> | shared_store_decls: <strong>{storeDecls}</strong> | store_commits: <strong>{storeCommits}</strong></p>\n" ++
    "<h2>Active Lines of Work (Fronts)</h2>\n" ++
    "<table><thead><tr><th>Front</th><th>Owner</th><th>State</th><th>Approval Policy</th><th>Approvals</th><th>Store Decls</th><th>Agents</th><th>Goal</th></tr></thead><tbody>" ++
    "".intercalate frontRows ++ "</tbody></table>\n" ++
    s!"<section><h2>Owner Approval Queue ({pendingApprovals.length} Pending)</h2><ul>{pendItems}</ul>" ++
    "<p class=\"meta\">Approve via CLI: <code>ixde-console run --socket &lt;sock&gt; --token-file &lt;tok&gt; front.approve &lt;id&gt;</code></p></section>"
  wrapHtmlDocument "Fronts Dashboard" body

/-- Render one Front's live agents, teammate approval log, and clickable declaration audit index. -/
def renderFrontDetailHtml (front : FrontSummaryView) (agents : List FrontAgentView)
    (approvals : List ApprovalItemView) (decls : List StoreDeclItemView) : String :=
  let agItems :=
    if agents.isEmpty then "<li><em>No agents registered yet.</em></li>"
    else "".intercalate (agents.map fun a => s!"<li><code>{htmlEscape a.summaryLine}</code></li>")
  let appItems :=
    if approvals.isEmpty then "<li><em>No teammate interactions yet.</em></li>"
    else "".intercalate (approvals.map fun a => s!"<li><code>{htmlEscape a.summaryLine}</code></li>")
  let declRows := decls.map fun d =>
    let badge :=
      if d.inConflict then "<span class=\"badge-bad\">CONFLICT</span>"
      else "<span class=\"badge-good\">resolved</span>"
    s!"<tr><td><a href=\"/spec/{htmlEscape front.frontId}/{htmlEscape d.name}\"><strong>{htmlEscape d.name}</strong></a></td>" ++
    s!"<td>{badge}</td><td><code>{htmlEscape d.hashShort}</code></td></tr>"
  let body :=
    phase2NavHtml ++
    s!"<h1>Front: {htmlEscape front.frontId}</h1>\n" ++
    s!"<p class=\"meta\">owner: <strong>{htmlEscape front.owner}</strong> | state: <code>{htmlEscape front.state}</code> | approval_policy: <code>{htmlEscape front.approvalPolicy}</code> | pending_approvals: <strong>{front.pendingApprovals}</strong></p>\n" ++
    s!"<p><strong>Goal:</strong> {htmlEscape front.goal}</p>\n" ++
    s!"<p class=\"meta\">last_build: <code>{htmlEscape front.lastBuild}</code> | last_test: <code>{htmlEscape front.lastTest}</code></p>\n" ++
    s!"<section><h2>Registered Disjoint Agents ({agents.length})</h2><ul>{agItems}</ul></section>\n" ++
    s!"<section><h2>Teammate Interaction &amp; Approval Log ({approvals.length})</h2><ul>{appItems}</ul></section>\n" ++
    s!"<section><h2>Auditable Formal Declarations in Store ({decls.length})</h2>" ++
    "<table><thead><tr><th>Declaration (Click to Audit IxON v6 Spec)</th><th>Status</th><th>64B B2M16 Hash</th></tr></thead><tbody>" ++
    "".intercalate declRows ++ "</tbody></table></section>"
  wrapHtmlDocument s!"Front {front.frontId}" body

/-- Render the WYSIWYS Audit-First `Ixsy` + Elaborated `IxON v6` Spec Navigator page
    (replaces standalone `IxSpec`: shows kernel-elaborated type, axiom fence, 64 B B2M16 hashes,
    clickable dependencies & dependents, Rule R1 `Ixsy` rendering, and surface Lean side-by-side). -/
def renderSpecAuditHtml (a : SpecAuditView) : String :=
  let verdictBadge :=
    if a.inConflict then "<span class=\"badge-bad\">UNRESOLVED CONFLICT</span>"
    else if !a.elabOk then "<span class=\"badge-bad\">ELABORATION FAILED</span>"
    else if a.standardAxiomsOnly then "<span class=\"badge-good\">STANDARD AXIOMS ONLY (VERIFIED)</span>"
    else s!"<span class=\"badge-warn\">NON-STANDARD / SORRY ({htmlEscape a.sorryStatus})</span>"
  let depLinks :=
    if a.dependencies.isEmpty then "<em>none</em>"
    else ", ".intercalate (a.dependencies.map fun d =>
      s!"<a href=\"/spec/{htmlEscape a.workspace}/{htmlEscape d}\"><code>{htmlEscape d}</code></a>")
  let rdepLinks :=
    if a.dependents.isEmpty then "<em>none</em>"
    else ", ".intercalate (a.dependents.map fun d =>
      s!"<a href=\"/spec/{htmlEscape a.workspace}/{htmlEscape d}\"><code>{htmlEscape d}</code></a>")
  let axBadges :=
    if a.axioms.isEmpty then "<span class=\"badge-good\">(zero axioms)</span>"
    else " ".intercalate (a.axioms.map fun ax => s!"<code>{htmlEscape ax}</code>")
  let body :=
    phase2NavHtml ++
    s!"<h1>Spec Audit: <code>{htmlEscape a.declName}</code> {verdictBadge}</h1>\n" ++
    s!"<p class=\"meta\">workspace: <a href=\"/front/{htmlEscape a.workspace}\"><code>{htmlEscape a.workspace}</code></a> | kind: <code>{htmlEscape a.declKind}</code> | sorry_status: <code>{htmlEscape a.sorryStatus}</code></p>\n" ++
    "<section><h2>Trusted Elaborated IxON v6 Specification (WYSIWYS)</h2>\n" ++
    s!"<pre>{htmlEscape (if a.elabOk then s!"{a.elaboratedKind} {a.declName} : {a.elaboratedType}" else s!"ERROR: {a.elabError}")}</pre>\n" ++
    s!"<p class=\"meta\"><strong>Axioms:</strong> {axBadges}</p>\n" ++
    s!"<p class=\"meta\"><strong>IxON v6 Const Addr:</strong> <code>{htmlEscape a.ixonConstAddr}</code><br>" ++
    s!"<strong>ElabClaimV2 Digest (E8 0B):</strong> <code>{htmlEscape a.elabClaimDigest}</code><br>" ++
    s!"<strong>PreDecl Hash (E9 1D):</strong> <code>{htmlEscape a.declHash}</code><br>" ++
    s!"<strong>Ixsy Rule R1 Context Digest:</strong> <code>{htmlEscape a.renderContextDig}</code></p></section>\n" ++
    "<section><h2>Bi-Directional Dependency Graph</h2>\n" ++
    s!"<p><strong>Dependencies ({a.dependencies.length}):</strong> {depLinks}</p>\n" ++
    s!"<p><strong>Dependents / Callers ({a.dependents.length}):</strong> {rdepLinks}</p></section>\n" ++
    "<div class=\"grid\">\n" ++
    s!"<section><h2>Ixsy Rule R1 PreDecl (E9 1D)</h2><pre>{htmlEscape a.ixsyPreDeclText}</pre></section>\n" ++
    s!"<section><h2>Materialized Surface Lean</h2><pre>{htmlEscape a.surfaceLeanText}</pre></section>\n" ++
    "</div>"
  wrapHtmlDocument s!"Spec Audit {a.declName}" body

/-- Render the Phase 3 Hardware Resource Capabilities, Revocable Leases & Capability Mail HTML page
    (100% XSS-escaped via proved `htmlEscape`, zero inline `<script>`, zero JSON, strict CSP). -/
def renderResourcesHtml (capResp : RpcResponse) : String :=
  let fOf (k : String) (d : String := "") : String :=
    match capResp.payload.fields.find? (·.key == k) with
    | some f => f.val
    | none   => d
  let numCores := fOf "num_cores" "0"
  let hkCount := fOf "housekeeping_count" "0"
  let hkMask := fOf "housekeeping_mask" "0x0"
  let computeMask := fOf "compute_mask" "0x0"
  let curTick := fOf "current_tick" "0"
  let defPolicy := fOf "default_policy" "require-owner"
  let liveLeases := fOf "live_leases" "0"
  let unreadMail := fOf "unread_mail" "0"
  let benchOwner := fOf "bench_owner" "owner"
  let benchActive := fOf "bench_active" "false"
  let benchHolder := fOf "bench_holder" "owner"
  let benchEpoch := fOf "bench_epoch" "0"
  let benchExclMask := fOf "bench_exclusive_mask" "0x0"
  let benchBadge :=
    if benchActive == "true" then "<span class=\"badge-warn\">ACTIVE (QUIET MODE)</span>"
    else "<span class=\"badge-good\">IDLE</span>"
  let coreRows := capResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "core" :: tokId :: owner :: mask :: effHolder :: leaseTag :: _ =>
      some (s!"<tr><td><code>core:{htmlEscape tokId}</code></td>" ++
            s!"<td>{htmlEscape owner}</td>" ++
            s!"<td><code>{htmlEscape mask}</code></td>" ++
            s!"<td><strong>{htmlEscape effHolder}</strong></td>" ++
            s!"<td><code>{htmlEscape leaseTag}</code></td></tr>")
    | _ => none
  let gpuRows := capResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "gpu" :: gpuId :: owner :: vramEp :: scrubs :: quiesced :: effHolder :: leaseTag :: _ =>
      let qBadge :=
        if quiesced == "true" then "<span class=\"badge-good\">quiesced</span>"
        else "<span class=\"badge-warn\">active</span>"
      some (s!"<tr><td><code>gpu:{htmlEscape gpuId}</code></td>" ++
            s!"<td>{htmlEscape owner}</td>" ++
            s!"<td><code>{htmlEscape vramEp}</code></td>" ++
            s!"<td><code>{htmlEscape scrubs}</code></td>" ++
            s!"<td>{qBadge}</td>" ++
            s!"<td><strong>{htmlEscape effHolder}</strong></td>" ++
            s!"<td><code>{htmlEscape leaseTag}</code></td></tr>")
    | _ => none
  let leaseRows := capResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "lease" :: lid :: res :: lender :: borrower :: issued :: expires :: status :: _ =>
      let stBadge :=
        if status == "active" then "<span class=\"badge-ok\">active</span>"
        else if status.startsWith "in-mail:" then s!"<span class=\"badge-warn\">{htmlEscape status}</span>"
        else if status == "returned" then "<span class=\"badge-good\">returned</span>"
        else s!"<span class=\"badge-bad\">{htmlEscape status}</span>"
      some (s!"<tr><td><code>#{htmlEscape lid}</code></td>" ++
            s!"<td><code>{htmlEscape res}</code></td>" ++
            s!"<td>{htmlEscape lender}</td>" ++
            s!"<td><strong>{htmlEscape borrower}</strong></td>" ++
            s!"<td><code>{htmlEscape issued}..{htmlEscape expires}</code></td>" ++
            s!"<td>{stBadge}</td></tr>")
    | _ => none
  let mailRows := capResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "mail" :: mid :: fromA :: toA :: tick :: claimed :: kindParts =>
      let kindDetails := "|".intercalate kindParts
      let clBadge :=
        if claimed == "true" then "<span class=\"badge-good\">claimed</span>"
        else "<span class=\"badge-warn\">unread</span>"
      some (s!"<tr><td><code>#{htmlEscape mid}</code></td>" ++
            s!"<td>{htmlEscape fromA}</td>" ++
            s!"<td><strong>{htmlEscape toA}</strong></td>" ++
            s!"<td><code>{htmlEscape tick}</code></td>" ++
            s!"<td>{clBadge}</td>" ++
            s!"<td><code>{htmlEscape kindDetails}</code></td></tr>")
    | _ => none
  let emptyRow (cols : Nat) (msg : String) : String :=
    s!"<tr><td colspan=\"{cols}\"><em>{htmlEscape msg}</em></td></tr>"
  let body :=
    phase2NavHtml ++
    "<h1>IxDE 0.7 — Hardware Resource Capabilities, Leases &amp; Capability Mail</h1>\n" ++
    "<section><h2>Hardware Pool Overview</h2>\n" ++
    s!"<p class=\"meta\">num_cores: <strong>{htmlEscape numCores}</strong> | " ++
    s!"housekeeping_mask (reserved for control plane): <code>{htmlEscape hkMask}</code> ({htmlEscape hkCount} cores) | " ++
    s!"compute_mask: <code>{htmlEscape computeMask}</code> | " ++
    s!"current_tick: <strong>{htmlEscape curTick}</strong> | " ++
    s!"default_policy: <code>{htmlEscape defPolicy}</code> | " ++
    s!"live_leases: <strong>{htmlEscape liveLeases}</strong> | " ++
    s!"unread_mail: <strong>{htmlEscape unreadMail}</strong></p></section>\n" ++
    "<section><h2>BenchCap Quiet-Mode Status</h2>\n" ++
    s!"<p>Status: {benchBadge} | owner: <code>{htmlEscape benchOwner}</code> | " ++
    s!"holder: <strong>{htmlEscape benchHolder}</strong> | " ++
    s!"bench_epoch: <code>{htmlEscape benchEpoch}</code> | " ++
    s!"exclusive_core_mask: <code>{htmlEscape benchExclMask}</code></p>\n" ++
    "<p class=\"meta\">Quiet-benchmark mode throttles competing compute fuel to 0 while never starving reserved housekeeping cores.</p></section>\n" ++
    s!"<section><h2>CoreSetCap Tokens ({coreRows.length})</h2>\n" ++
    "<table><thead><tr><th>Token ID</th><th>Owner</th><th>Mask</th><th>Effective Holder</th><th>Lease</th></tr></thead><tbody>" ++
    (if coreRows.isEmpty then emptyRow 5 "No compute core-set tokens allocated." else "".intercalate coreRows) ++
    "</tbody></table></section>\n" ++
    s!"<section><h2>GpuExclusiveCap Devices ({gpuRows.length})</h2>\n" ++
    "<table><thead><tr><th>GPU ID</th><th>Owner</th><th>VRAM Epoch</th><th>Scrub Count</th><th>Quiesced</th><th>Effective Holder</th><th>Lease</th></tr></thead><tbody>" ++
    (if gpuRows.isEmpty then emptyRow 7 "No exclusive GPU devices configured." else "".intercalate gpuRows) ++
    "</tbody></table></section>\n" ++
    s!"<section><h2>Active &amp; Historical Revocable Leases ({leaseRows.length})</h2>\n" ++
    "<table><thead><tr><th>Lease ID</th><th>Resource</th><th>Lender</th><th>Borrower</th><th>Issued..Expires</th><th>Status</th></tr></thead><tbody>" ++
    (if leaseRows.isEmpty then emptyRow 6 "No resource leases recorded yet." else "".intercalate leaseRows) ++
    "</tbody></table></section>\n" ++
    s!"<section><h2>Capability Mail Queue ({mailRows.length})</h2>\n" ++
    "<table><thead><tr><th>Mail ID</th><th>From</th><th>To</th><th>Tick</th><th>Claimed</th><th>Kind / Details</th></tr></thead><tbody>" ++
    (if mailRows.isEmpty then emptyRow 6 "No capability mail entries yet." else "".intercalate mailRows) ++
    "</tbody></table></section>"
  wrapHtmlDocument "Resources & Capability Mail" body

/-- Render the Phase 4 Self-Hosting Convergence & Certified Milestones HTML page
    (100% XSS-escaped via proved `htmlEscape`, zero inline `<script>`, zero JSON, strict CSP). -/
def renderConvergenceHtml (sipResp msResp : RpcResponse) : String :=
  let fOf (resp : RpcResponse) (k : String) (d : String := "") : String :=
    match resp.payload.fields.find? (·.key == k) with
    | some f => f.val
    | none   => d
  let shortHex (s : String) : String :=
    if s.length ≤ 16 then s else (s.take 16).toString ++ "..."
  let totalSvcs := fOf sipResp "total_services" "0"
  let nativeVer := fOf sipResp "native_verified" "0"
  let compIxsip := fOf sipResp "compiled_ixsip" "0"
  let hostLean := fOf sipResp "host_lean" "0"
  let msCount := fOf msResp "milestone_count" "0"
  let latestEp := fOf msResp "latest_epoch" "0"
  let gitSyncedCnt := fOf msResp "git_synced_count" "0"
  let zoneAid := fOf msResp "zone_aid" "-"
  let notaryReady := fOf msResp "notary_ready" "false"
  let sipRows := sipResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "sip" :: sid :: dname :: sk :: _stgt :: ec :: stage :: bytes :: slabs :: runs :: dig :: logParts =>
      let logSummary := "|".intercalate logParts
      let stageBadge :=
        if stage == "native-ixosd-verified" then "<span class=\"badge-good\">native-ixosd-verified</span>"
        else if stage == "compiled-ixsip" then "<span class=\"badge-ok\">compiled-ixsip</span>"
        else s!"<span class=\"badge-warn\">{htmlEscape stage}</span>"
      some (s!"<tr><td><code>{htmlEscape sid}</code></td>" ++
            s!"<td>{htmlEscape dname}</td>" ++
            s!"<td><code>{htmlEscape sk}</code></td>" ++
            s!"<td><code>{htmlEscape ec}</code></td>" ++
            s!"<td>{stageBadge}</td>" ++
            s!"<td><code>{htmlEscape bytes}</code></td>" ++
            s!"<td><code>{htmlEscape slabs}</code></td>" ++
            s!"<td><code>{htmlEscape runs}</code></td>" ++
            s!"<td><code>{htmlEscape (shortHex dig)}</code></td>" ++
            s!"<td><code>{htmlEscape logSummary}</code></td></tr>")
    | _ => none
  let msRows := msResp.payload.items.filterMap fun item =>
    match item.splitOn "|" with
    | "ms" :: mid :: fid :: ep :: decls :: clean :: synced :: fsck :: whirB :: claimDig :: _whirAddr :: _nsAddr :: nsOid :: _ =>
      let cleanBadge :=
        if clean == "true" then "<span class=\"badge-good\">clean</span>"
        else "<span class=\"badge-warn\">wip</span>"
      let syncBadge :=
        if synced == "true" then "<span class=\"badge-good\">synced</span>"
        else "<span class=\"badge-warn\">local</span>"
      let fsckBadge :=
        if fsck == "true" then "<span class=\"badge-good\">fsck-ok</span>"
        else "<span class=\"badge-warn\">pending</span>"
      some (s!"<tr><td><code>#{htmlEscape mid}</code></td>" ++
            s!"<td><a href=\"/front/{htmlEscape fid}\"><strong>{htmlEscape fid}</strong></a></td>" ++
            s!"<td><code>{htmlEscape ep}</code></td>" ++
            s!"<td><code>{htmlEscape decls}</code></td>" ++
            s!"<td>{cleanBadge}</td>" ++
            s!"<td><code>{htmlEscape whirB} B</code></td>" ++
            s!"<td>{syncBadge}</td>" ++
            s!"<td>{fsckBadge}</td>" ++
            s!"<td><code>{htmlEscape (shortHex claimDig)}</code></td>" ++
            s!"<td><code>{htmlEscape (shortHex nsOid)}</code></td></tr>")
    | _ => none
  let emptyRow (cols : Nat) (msg : String) : String :=
    s!"<tr><td colspan=\"{cols}\"><em>{htmlEscape msg}</em></td></tr>"
  let notaryBadge :=
    if notaryReady == "true" then "<span class=\"badge-good\">SLH-DSA ready</span>"
    else "<span class=\"badge-warn\">lazy-init</span>"
  let body :=
    phase2NavHtml ++
    "<h1>IxDE 0.7 — Self-Hosting Convergence &amp; Certified Milestones</h1>\n" ++
    "<section><h2>Self-Hosting Convergence Summary</h2>\n" ++
    s!"<p class=\"meta\">total_services: <strong>{htmlEscape totalSvcs}</strong> | " ++
    s!"native_ixosd_verified: <strong>{htmlEscape nativeVer}</strong> | " ++
    s!"compiled_ixsip: <strong>{htmlEscape compIxsip}</strong> | " ++
    s!"host_lean: <strong>{htmlEscape hostLean}</strong></p>\n" ++
    s!"<p class=\"meta\">summary: <code>{htmlEscape sipResp.payload.summary}</code></p>\n" ++
    s!"<h3>Native IxOS SIPs &amp; Self-Hosted Services ({sipRows.length})</h3>\n" ++
    "<table><thead><tr><th>Service ID</th><th>Display Name</th><th>Source Kind</th><th>Entry Const</th>" ++
    "<th>Stage</th><th>Artifact Bytes</th><th>Slabs (free/total)</th><th>Verified Runs</th>" ++
    "<th>Digest</th><th>Log Summary</th></tr></thead><tbody>" ++
    (if sipRows.isEmpty then emptyRow 10 "No tracked self-hosting services registered." else "".intercalate sipRows) ++
    "</tbody></table></section>\n" ++
    "<section><h2>Certified Milestones (F8 03 + &lt; 500 KiB CertiWHIR F9 04 + PQ SLH-DSA IxNS EA 07 + 3B Git-Diet)</h2>\n" ++
    s!"<p class=\"meta\">milestones: <strong>{htmlEscape msCount}</strong> | " ++
    s!"latest_epoch: <strong>{htmlEscape latestEp}</strong> | " ++
    s!"git_synced: <strong>{htmlEscape gitSyncedCnt}</strong> | " ++
    s!"zone_aid: <code>{htmlEscape (shortHex zoneAid)}</code> | " ++
    s!"pq_notary: {notaryBadge}</p>\n" ++
    "<table><thead><tr><th>Milestone</th><th>Front</th><th>Epoch</th><th>Decls</th>" ++
    "<th>Clean Specs</th><th>WHIR Bytes</th><th>Git Synced</th><th>git fsck</th>" ++
    "<th>Claim Digest</th><th>NS Commit OID</th></tr></thead><tbody>" ++
    (if msRows.isEmpty then emptyRow 10 "No certified milestones sealed yet." else "".intercalate msRows) ++
    "</tbody></table></section>"
  wrapHtmlDocument "Convergence & Milestones" body

/-- Serve static CSS under loopback-only, read-only, strict-CSP headers (`style-src 'self'`). -/
def renderCssProjection (bindHost : String) (method : HttpMethod) : Except String HttpResponse :=
  if bindHost != LOOPBACK_BIND_HOST then
    .error s!"web projection: non-loopback bindHost '{bindHost}' refused (must be 127.0.0.1)"
  else if !method.isReadOnly then
    .error s!"web projection: mutating HTTP method {repr method} refused (read-only projection)"
  else
    .ok {
      bindHost := LOOPBACK_BIND_HOST
      statusCode := 200
      headers := [
        { name := "Content-Type", value := "text/css; charset=utf-8" },
        { name := "Content-Security-Policy", value := STRICT_CSP_HEADER },
        { name := "X-Content-Type-Options", value := "nosniff" },
        { name := "X-Frame-Options", value := "DENY" },
        { name := "Referrer-Policy", value := "no-referrer" },
        { name := "Cache-Control", value := "no-store" }
      ]
      body := if method == .head then "" else IXDE_STATIC_CSS
    }

/-- Pure HTTP/1.1 request-line parser (`METHOD /path HTTP/1.x`). -/
def parseHttpRequestLine (rawReq : String) : Except String (HttpMethod × String) :=
  let firstLine := (rawReq.splitOn "\n").headD "" |>.trimAscii.toString
  match (firstLine.splitOn " ").filter (!·.isEmpty) with
  | mStr :: pathStr :: _ =>
    let method? : Option HttpMethod := match mStr with
      | "GET"    => some .get
      | "HEAD"   => some .head
      | "POST"   => some .post
      | "PUT"    => some .put
      | "DELETE" => some .delete
      | "PATCH"  => some .patch
      | _        => none
    match method? with
    | none => .error s!"unsupported HTTP method '{mStr}'"
    | some m =>
      let cleanPath := (pathStr.splitOn "?").headD pathStr
      if !cleanPath.startsWith "/" then .error s!"malformed HTTP path '{pathStr}'"
      else .ok (m, cleanPath)
  | _ => .error "malformed HTTP request line"

private def httpStatusReason : Nat → String
  | 200 => "OK"
  | 400 => "Bad Request"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 500 => "Internal Server Error"
  | _   => "Status"

/-- Serialize a strict-CSP `HttpResponse` into canonical HTTP/1.1 wire bytes. -/
def serializeHttpResponse (resp : HttpResponse) : ByteArray :=
  let bodyBytes := resp.body.toUTF8
  let hdrLines := resp.headers.map fun h => s!"{h.name}: {h.value}\r\n"
  let headStr :=
    s!"HTTP/1.1 {resp.statusCode} {httpStatusReason resp.statusCode}\r\n" ++
    "".intercalate hdrLines ++
    s!"Content-Length: {bodyBytes.size}\r\n" ++
    "Connection: close\r\n\r\n"
  headStr.toUTF8 ++ bodyBytes

/-! ## 4. Machine-Checked Strict-CSP & Read-Only Loopback Theorems (Standard Axioms Only) -/

/-- Every successful `renderHttpProjection` binds strictly to `127.0.0.1` and emits the exact
    `Content-Security-Policy: default-src 'none'; style-src 'self'` header! -/
theorem httpProjection_strict_csp_and_loopback
    {host : String} {m : HttpMethod} {body : String} {resp : HttpResponse}
    (h : renderHttpProjection host m body = .ok resp) :
    resp.bindHost = LOOPBACK_BIND_HOST ∧
    { name := "Content-Security-Policy", value := STRICT_CSP_HEADER } ∈ resp.headers := by
  unfold renderHttpProjection at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      refine ⟨rfl, ?_⟩
      simp [strictReadOnlyHeaders]

/-- Any non-loopback bind host (`≠ "127.0.0.1"`) is refused fail-closed! -/
theorem httpProjection_rejects_non_loopback {host : String} (hne : host ≠ LOOPBACK_BIND_HOST)
    (m : HttpMethod) (body : String) :
    (renderHttpProjection host m body).isOk = false := by
  unfold renderHttpProjection
  have hneB : (host != LOOPBACK_BIND_HOST) = true := by simp [bne_iff_ne, hne]
  simp [hneB, Except.isOk, Except.toBool]

/-- Any mutating HTTP method (`POST`, `PUT`, `DELETE`, `PATCH`) is refused fail-closed! -/
theorem httpProjection_rejects_mutating_method {m : HttpMethod} (hmut : m.isReadOnly = false)
    (host body : String) :
    (renderHttpProjection host m body).isOk = false := by
  unfold renderHttpProjection
  split
  · rfl
  · simp [hmut, Except.isOk, Except.toBool]

end IxDE.Console.Html
