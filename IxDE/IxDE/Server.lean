import IxDE.Server.Unix
import IxDE.Server.Safety
import IxDE.Server.Journal
import IxDE.Server.Proto
import IxDE.Server.Goals
import IxDE.Server.Dispatcher

/-!
# `IxDE.Server` — Gate G2 `ixde-server` Control-Plane Barrel Module (ZERO JSON)

Re-exports:
- `IxDE.Server.Unix`: `0o600` `AF_UNIX` sockets, length-prefixed binary framing, `dup2(2,1)`, `fsync`, `lstat`
- `IxDE.Server.Safety`: Fail-closed path & symlink confinement (`.git`/`.lake`/`.lane`/`.ixde`/`..`/NUL/symlinks)
- `IxDE.Server.Journal`: Binary `E9 0B` pre-mutation journals (`MERGEBATCH`/`SUBMIT` + `READY`) & crash recovery
- `IxDE.Server.Proto`: Binary `EA 13` `IxON v6` RPC wire protocol, ergonomic `.ixon` rendering, `0/1/2` exit codes, `Help`
- `IxDE.Server.Goals`: Hierarchical proof-gated goals (`accept` rejects `sorryAx`), lane-subtree tokens (`LANE_CLOSED`), cursor/dedup inbox
- `IxDE.Server.Dispatcher`: Concurrent in-process & Unix-socket server engine
-/
