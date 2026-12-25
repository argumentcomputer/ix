import IxOS.Shell

/-!
# 100% Pure-Ix Catalog & Interactive Shell SIP Entrypoints (`IxShellApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in either SIP!**):

1. `IxShellMod.ixCatalogStep` (`EntryKind.actor`, `ixCatalogAddr`):
   Unprivileged content-addressed Catalog + streamed Store SIP (`ch0` = `chanRecv CatalogReq`,
   `ch1` = `chanSend CatalogResp`), seeding all 18 apps and streaming `.ixsip` packages up to
   2 MiB in 4,093-byte chunks.
2. `IxShellMod.ixShellStep` (`EntryKind.actor`, `ixShellAddr`):
   Capability-native interactive IxOS Shell SIP supporting `caps`, `where`, `lock`, `ls`,
   `enter`, `up`, `root`, `read`, `write`, `mkdir`, `mv`, `rm`, `rmdir`, `info`, `analyze`
   (zero-copy `PF_R` pure-Ix handoff), `apps`, `find`, `inspect`, `load`, `alias`, `run`
   (`--ro`/`--rw`/`--mock`), `pipe` (linear + dynamic `StreamConfig` + zero-copy `tee`
   fan-out), `kill`, `wait`, and clean `quit`.
-/

set_option autoImplicit false

namespace IxShellMod

open IxOS.Shell

/-- 100% pure-Ix Catalog/Store SIP actor entrypoint. -/
def ixCatalogStep (st : CatalogState) (ev : CatalogEvent) : CatalogStep CatalogState :=
  runCatalogActor st ev

/-- 100% pure-Ix Capability-Native Interactive Shell SIP actor entrypoint. -/
def ixShellStep (st : ShellState) (ev : ShellEvent) : ShellStep ShellState :=
  runShellActor st ev

end IxShellMod
