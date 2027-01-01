import IxDE.Server.Unix
import IxDE.Server.Safety
import IxDE.Server.Journal
import IxDE.Server.Proto
import IxDE.Server.Goals
import IxDE.Server.Fronts
import IxDE.Server.Approval
import IxDE.Server.SpecAudit
import IxDE.Server.DevBuild
import IxDE.Server.ResourceMail
import IxDE.Server.SelfHost
import IxDE.Server.MilestoneSync
import IxDE.Server.Dispatcher

/-!
# `IxDE.Server` — Gate G2 + Phase 1/2/3/4 Multi-Agent `ixde-server` Control-Plane Barrel Module (ZERO JSON)

Re-exports:
- `IxDE.Server.Unix`: `0o600` `AF_UNIX` sockets, loopback HTTP listener, length-prefixed binary framing, `dup2(2,1)`, `fsync`, `lstat`
- `IxDE.Server.Safety`: Fail-closed path & symlink confinement (`.git`/`.lake`/`.lane`/`.ixde`/`..`/NUL/symlinks)
- `IxDE.Server.Journal`: Binary `E9 0B` pre-mutation journals (`MERGEBATCH`/`SUBMIT` + `READY`) & crash recovery
- `IxDE.Server.Proto`: Binary `EA 13` `IxON v6` RPC wire protocol, ergonomic `.ixon` rendering, `0/1/2` exit codes, `Help`
- `IxDE.Server.Goals`: Hierarchical proof-gated goals (`accept` rejects `sorryAx`), lane-subtree tokens (`LANE_CLOSED`), cursor/dedup inbox
- `IxDE.Server.Fronts`: First-class Lines of Work ("Fronts"), disjoint agent workspace isolation & proofs, topological `PreDecl` sort
- `IxDE.Server.Approval`: Owner-approved teammate↔agent interaction queue & per-front policies with soundness proofs
- `IxDE.Server.SpecAudit`: WYSIWYS Rule R1 `Ixsy` + elaborated `IxON v6` spec, axiom fence, and dependency navigator
- `IxDE.Server.DevBuild`: Server-wide `ixcc-dev` shared-cache compiler & confined seccomp `--exe` / 4-core `ixosd-native` SIP test runner
- `IxDE.Server.ResourceMail`: Unique linear hardware capabilities (`CoreSetCap`, `BenchCap`, `GpuExclusiveCap`), revocable leases `(LeaseCap, RevokeCap)`, and zero-race capability mail
- `IxDE.Server.SelfHost`: Self-hosting SIP convergence registry, zero-leak `MEMSTAT` parser, live `ixosd-native` runner, and confined dogfooding importer
- `IxDE.Server.MilestoneSync`: Certified milestone sealing (`F8 03` + `< 500 KiB` `CertiWHIR` `F9 04`), real PQ `SLH-DSA` `IxNS` (`EA 07`), and Class-Based 3B Git-Diet sync & verification
- `IxDE.Server.Dispatcher`: Concurrent in-process & Unix-socket server engine
-/
