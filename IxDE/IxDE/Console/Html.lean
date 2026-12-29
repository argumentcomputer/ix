import IxDE.AgentM.Wire
import IxDE.Wiki.Core
import IxDE.Issues.Core
import IxDE.Issues.Reviews
import IxDE.Infra.Spec
import IxDE.Infra.Machine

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
