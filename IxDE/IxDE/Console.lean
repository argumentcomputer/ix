import IxDE.Console.Ixsy
import IxDE.Console.Html
import IxDE.Console.Web
import IxDE.Console.Repl

/-!
# `IxDE.Console` — Gate G5 + Phase 2 Closed-Registry REPL, `Ixsy` Viewer & Live Loopback Strict-CSP Web UI (ZERO JSON)

Re-exports:
- `IxDE.Console.Ixsy`: Direct `IxON v6` object viewer with explicit Ontology Rule R1
  `renderContext = (printerVersion, envRoot, ixnsRoot, metadataDigest)`.
- `IxDE.Console.Html`: Strict-CSP `127.0.0.1` read-only HTML projection (`default-src 'none'; style-src 'self'`)
  with proved XSS-safe escaping (`htmlEscape_no_raw_angle_brackets`) for fronts, approvals, WYSIWYS spec audits,
  wiki, issues, reviews, and fleet status.
- `IxDE.Console.Web`: Live `127.0.0.1` loopback read-only HTTP server backed by `ixde-server` over `0o600` `AF_UNIX`.
- `IxDE.Console.Repl`: Closed-registry console command dispatcher across `Server`, `Front`, `Store`, `Dev`, `Wiki`,
  `Issues`, `AgentM`/`TraceCert`, `Infra`, `Ixsy`, and `Html` rendering ergonomic `.ixon` (via `IxDE.IxonData`)
  or binary `E9 0F` wire bytes.
-/
