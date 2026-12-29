import IxDE.Wiki.Wire
import IxDE.Wiki.Core

/-!
# `IxDE.Wiki` — Gate G5 Verso/Markdown Wiki Barrel Module (`E9 18`, ZERO JSON)

Re-exports:
- `IxDE.Wiki.Wire`: Canonical `crates/ixde-git` binary wire codecs (`u32` LE lengths, `GitOid`,
  `128`-hex `B2M16` decoder, `F9 20..22` / `F9 04..05` / `F9 00/02` header predicates)
- `IxDE.Wiki.Core`: Causal `WikiPageOp` (`E9 18`), `WikiIndexEntry`, `ixon://<128-hex>`
  citation verification against pinned `env_root`, deterministic backlinks, `/plans.ixon`
  (ergonomic `.ixon` via `IxDE.IxonData`, ZERO JSON) + `/llms.txt`, and proved copy-only
  `wikiPromote`.
-/
