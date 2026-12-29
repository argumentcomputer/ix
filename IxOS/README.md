# IxOS — A Living Runtime Operating System for Ix

`IxOS` is a pure-Ix, formally verified operating-system runtime core (authored in pure `Init`
Lean 4 and compiled by `IxCC`) built around
the thesis that **a language runtime is already a mini-OS**—and by turning it into a
**single long-lived host process** that manages memory slabs, cooperative M:N
scheduling, admission, and zero-copy typed IPC for *all* running Ix programs, it can
progressively **eat Linux from the inside out** until only a thin bare-metal Ring-0
tender remains.

This package (`«ix-os»`) has **zero external dependencies** (pure `Init`, host Lean `4.37.1`,
zero `sorry`, zero `partial`, zero `unsafe`, standard Lean axioms only) so the monitor
state machine itself stays within the fragment compilable by `IxCC`.

---

## 1. Architecture: Living Runtime + Swappable Tender

```
┌────────────────────────────────────────────────────────────────────────┐
│                Living IxOS Host Process (Single CR3)                   │
│                                                                        │
│  ┌────────────┐   Chan(a_T) zero-copy    ┌────────────┐                │
│  │   SIP A    │◄────────────────────────►│   SIP B    │                │
│  │ (RX .text) │  frozen rc<0 / move (!)  │ (RX .text) │                │
│  └─────┬──────┘                          └─────┬──────┘                │
│        │ direct call rel32                     │ direct call rel32     │
│        ▼ (yield / slab / ipc / io)             ▼                       │
│  ┌──────────────────────────────────────────────────────────────────┐  │
│  │          IxOS Monitor Core (Pure Ix, compiled by IxCC)           │  │
│  │  • Code admission & elfHash deduplication (Ring0Sip / Claim)     │  │
│  │  • Shared OS Slab & Frozen/Exchange Arena Manager (Memory.lean)  │  │
│  │  • Content-Addressed Typed Channel Broker (Ipc.lean)             │  │
│  │  • Cooperative M:N Fuel-Metered Scheduler (Scheduler.lean)       │  │
│  └───────────────────────────────┬──────────────────────────────────┘  │
│                                  │                                     │
│  ┌───────────────────────────────▼──────────────────────────────────┐  │
│  │                 Thin Platform Tender (Swappable)                 │  │
│  │  • W^X .text loader (2 GiB code window, load-time rel32 patch)   │  │
│  │  • Coroutine stack-switch & SIP entry trampoline (sole indirect) │  │
│  │  • Stage 1 (Linux): mmap/mprotect, clone/futex, epoll, host I/O  │  │
│  │  • Stage 3 (Bare metal / KVM): frames, page tables, APIC, VirtIO │  │
│  └──────────────────────────────────────────────────────────────────┘  │
└────────────────────────────────────────────────────────────────────────┘
```

### Core Design Decisions

1. **Zero Indirect Calls and Zero `syscall` in SIP Code (Preserving `IxCC` D20)**
   - Admitted SIP `.text` obeys `IxCC.Ring0` (`op_rows_no_privileged_opcode` and
     `op_rows_direct_control_and_unprivileged`): no `0F 05` (`syscall`), no privileged
     instructions, no indirect `jmp`/`call r/m64`.
   - All admitted `.text` images live inside a single 2 GiB code window (e.g.,
     `0xFFFFFFFFC0000000+` in Ring 0, matching `IxCC.Ring0.UpperHalf`, or a 2 GiB
     `mmap` reservation on Linux), deduplicated by 256-bit `elfHash`.
   - At load time (while `.text` is RW, before `mprotect` to `RX`), the tender patches
     direct `call rel32` displacements to the fifteen fixed runtime service stubs
     (`ixos_yield`, `ixos_slab_alloc`, `ixos_slab_free`, `ixos_ipc_send`,
     `ixos_ipc_recv`, `ixos_freeze_arena`, `ixos_drop_arena`, `ixos_io`, `ixos_exit`,
     `ixos_lookup_entry`, `ixos_spawn`, `ixos_kill`, `ixos_load_code`,
     `ixos_open_chan`, `ixos_spawn_typed`).
   - The **only** indirect control transfer is the tender's entry/resume trampoline.

2. **Shared Slab & Arena Memory Manager (No Tracing GC, Zero Cross-Process Stranding)**
   - `IxCC`'s compiled code uses verified Perceus reference counting + FBIP in-place
     reuse across 71 size classes (`IxCC.Rt.Rc.Classes`, 0% internal waste for 1–32
     words, <25% up to 2,048 words). Pure Ix values are acyclic, so no cycle collector
     is needed.
   - To eliminate the cross-class and cross-process fragmentation of monolithic static
     bump arenas (`IxCC.Rt.Rc.SpaceBound`), `IxOS.Memory` introduces a **single shared
     OS slab pool**:
     - **Private slabs (`.sipPrivate owner cls`):** Power-of-2 aligned slabs (one size
       class per slab for small classes `1..50`; direct page runs for `≥ 4 KiB` classes
       `51..71`). Fast-path `alloc`/`dec` stay local and lock-free via `ctx`; when a
       slab's `usedCells` hits `0`, it returns immediately to `.free` and can serve
       *any* other size class or *any* other SIP.
     - **Frozen immutable arenas (`.frozenArena aid`):** A SIP seals canonical-layout
       data with `rc := INT32_MIN` (`rc < 0`, already ignored as read-only by
       `IxCC.Rt.Rc.Gen.Procs.inc`/`dec`) and flips backing pages read-only (`PROT_READ`
       / `PF_R`). Any number of SIPs across any cores read the same pointers with zero
       copies and zero atomic RC traffic; the monitor tracks a reference multiset
       `refs : List ArenaRef` (covering both `.sip SipId` holders and `.inChannel ChanId`
       in-flight messages) and reclaims all backing slabs when the last reference drops.
     - **Exchange slabs (`.inTransit cid`, unique `!` ownership transfer):** Singularity-style
       zero-copy ownership move: sender detaches an owned slab into a typed channel,
       immediately losing write permission; receiver attaches it as its own private slab
       and may mutate it in place via FBIP.
     - **Dynamic multi-slab heap growth & boundary compaction (`--ixos-slab` / `--ixos`):**
       Compiled pure-Ix SIPs are not capped at a single 64 KiB slab: `IxCC.X86.FuelSafepoint`
       rewrites verified idempotent bump-allocation OOM edges to a cold `ixos_slab_alloc`
       refill stub (`StubId.slabAlloc = 1`) that links fresh 64 KiB slabs onto an intrusive
       chain headed at `[r15 - 8]` (`IxCC.Rt.reservedOffs`), updates `bump`/`limit`, and
       retries in place (while enforcing per-account `Account.slabQuota` fail-closed via
       `MonitorState.step (.allocSlab ...)`). Because pure Ix state at an actor step boundary
       is a self-describing, acyclic DAG, `ixosd` compacts live actor state back into slab 0
       (preserving held `PF_R` frozen pointers zero-copy) and releases every dead extra slab
       via `ixos_slab_free` back to the global pool while the actor is still alive—defeating
       cross-SIP fragmentation with zero tracing GC, zero stack maps, and zero write barriers.

3. **Content-Addressed Zero-Copy Typed IPC (`Chan a_T`)**
   - Every Ix inductive type has an $\alpha$-invariant 256-bit Ix 0.6.0 B2M16 address `a_T`
     (256-bit prefix of its BLAKE3-256 Ixon hash). Channels are typed by `typeAddr : Digest`
     (`IxOS.Ipc`).
   - Two independently compiled SIPs exchange raw heap pointers whenever both pin the
     same `a_T` under a **canonical cross-SIP boundary layout** (constructor tag = Ixon
     `cidx`, relevant fields in canonical `PropWhen` order, standard 8-byte `IxCC` RC
     header, canonical arrays/bignums, first-order values only—no closures across SIPs).

4. **Go-Style Cooperative M:N Scheduling**
   - Matches `IxCC.Ring0.UpperHalf`'s fuel-metered execution model: compiler-inserted
     safepoints at function prologues and loop back-edges decrement per-SIP fuel in
     `ctx` and call `ixos_yield` when exhausted (or when blocking on IPC/I/O).
   - Context switches happen only at statically known safepoints via the tender's stack
     switch across $K$ worker OS threads / CPU cores (`IxOS.Scheduler`).

---

## 2. `.ixsip` Binary Format & Stage 1 Living-Runtime Host Blueprint

Rather than wrapping compiled programs in Linux ELF64 executables with a `0F 05` (`syscall`)
shell (`IxCC.X86.Exe.Shell`), `IxOS` loads a minimal custom position-independent image format
**`.ixsip`** (executable codec, validator, relocation patcher, and admission cache in
`IxOS.Format`; machine-checked proofs in `IxOS.FormatProof`).

### 2.1 Processes, Entrypoints, `load` vs. `spawn`, and Programmer UX

IxOS cleanly separates **immutable verified code** from **live execution domains**:

- **`CodeModule` (`.ixsip` file)** — immutable, verified `.text` + `.rodata` + multi-entrypoint
  table `entries : List EntrySpec`, content-addressed by `codeHash`. Loading an `.ixsip` does
  **not** run anything; it maps `.text` `RX` once in the 2 GiB code window and registers every
  exported function in the living runtime's **Function Registry**:
  ```
  targetAddr (256-bit Ixon hash)  ──►  (codeId, textOffset, EntryKind, params, retType)
  ```
- **Process / SIP (`SipId`)** — a live isolation, memory, and capability domain instantiated
  from any loaded `targetAddr` via `spawnEntry(caller?, account, targetAddr, args)`. Because
  spawning allocates only a small stack + initial slab (no page table, no `.text` copy),
  a SIP *is* the lightweight concurrency unit (Erlang/Singularity style): zero shared mutable
  memory, zero data races, zero atomic RC, and 100% crash/kill reclamation.
- **No mandatory `main` name or separate file:** Programmers mark any function(s) in any module
  with `@[ixos_entry]` (or select any third-party definition at build time with
  `ixcc compile --ixos --entry <name|addr>`). One `.ixsip` can export multiple cooperating
  roles (e.g. `supervisor`, `worker`, `parsePacket`) sharing one `RX` `.text` mapping.
- **Pure vs. monadic entrypoints (`EntryKind`):**
  - `.pure` (`A₁ → … → Aₖ → B`): side-effect-free; `validateImage` forbids IPC/arena/IO stubs
    (`validateImage_pure_no_effect_stubs`), enabling zero-capability safety, deterministic
    memoization, and fork-join parallelism (`IxCC.Sys.Thread.Model`).
  - `.monadic` (`A₁ → … → Aₖ → RtM R`): direct-style coroutine over the primitive runtime
    interaction monad `IxOS.RtM`, lowered to direct `call rel32` into the 15 fixed `StubId`s.
  - `.monadicStep`: `IxCC.Sys.Session` X4 `StepMachine` (`init` + `step` with an empty stack
    between yields, enabling trivial single-root boundary compaction and pure-Ix zero-copy
    IPC / lookup / dynamic spawn via `StepReq` kinds `0..7`: `arg`, `write`, `writeErr`,
    `exit`, `read`, `yield`, `rtOp`, `bufPut`).
  - `.actor`: persistent-heap pure-Ix stateful service (`cx_init` runs once at SIP startup
    so live Ix algebraic data structures and held `PF_R` frozen pointers persist across
    IPC messages and direct isolated `.pure` calls via `ixos_call_typed` / `IXOS_SELF_SIP`).
    Held `FROZEN` arenas and exclusive `OWNED` slabs forward zero-copy, while newly
    constructed Ix return values evacuate into fresh isolated slabs at the boundary.
- **Typed zero-copy spawn arguments (`SpawnArg`):** Unlike Unix string `argv`, `spawnEntry`
  typechecks every argument against `EntrySpec.params` (exact 256-bit `typeAddr`), supporting
  inline scalars, zero-copy `.frozen` pointers (atomically adding `.sip child` to `arena.refs`),
  zero-copy `.owned` slabs (atomically transferring exclusive write ownership), and typed
  channel capabilities (`.chanSend` / `.chanRecv`).

### 2.2 Users, Principals & Zero Ambient Authority (`PrincipalId` + `Account`)

Instead of Linux's ambient-authority `uid` / `root` (`uid = 0`):

- **Principals & Hierarchical Accounts (`Account`):** Every user or service principal is
  identified by a `PrincipalId` + 256-bit `principalKey : Digest` and owns hierarchical
  `Account` scopes (slab quota, fuel weight, subtree teardown via `killAccount`, and
  scrub-on-cross-principal slab reuse).
- **Zero ambient authority:** Belonging to Alice's `PrincipalId` grants a SIP *zero* automatic
  file, IPC, or spawn rights. Every SIP carries an explicit capability set `SipRecord.caps : List SipCap`
  (`lookup`, `load`, `spawn acc`, `kill acc`, `monitorView`), enforced directly inside
  `MonitorState.step` (`admitCodeBy`, `lookupEntryBy`, `spawnEntryWithCaps`, `killSipBy`,
  `killAccountBy`, `dropCaps`, `queryMonitorStats`) with non-amplification on spawn,
  irreversible self-attenuation (`dropCaps`), and automatic revocation on exit/kill
  (proved in `IxOS.CapProof`).
- **No `uid = 0` god user (Steward pattern):** Boot-time administrative powers are split across
  minimal isolated system SIPs (such as the pure-Ix **Steward SIP** in `IxOS.Steward`), which
  unprivileged confined SIPs contact over pinned α-invariant typed IPC (`StewardReq` / `StewardResp`)
  for audited, least-privilege actions instead of ambient privilege escalation.

### 2.3 User Input, Shell SIP & Primitive Runtime Monad (`IxOS.RtM`)

User input is captured by an ordinary, unprivileged **Shell SIP** running under the user's
`PrincipalId` (receiving keystrokes over `Chan ConsoleInput` from a Stage 1 Linux `stdin`/pty
bridge or a Stage 3 Console Driver SIP). Human command names and `$PATH` stay outside the
trusted Monitor Core inside a **Catalog / Store SIP**:

1. Shell SIP resolves `"parsePacket" ↦ targetAddr` via the Catalog SIP (or accepts a raw hash);
2. Shell SIP calls `RtM.lookupEntry lookupCap targetAddr` against the Monitor's Function Registry;
3. On a miss (`none`), Shell SIP fetches `.ixsip` bytes from the Store SIP and calls
   `RtM.loadCode loadCap mod` (verified via `AdmissionCache` / `AdmissionProof`);
4. Shell SIP calls `RtM.spawn spawnCap targetAddr args` to launch the child SIP with typed args.

All runtime communication is exposed to Ix programmers through one **kernel-pure algebraic
interaction monad** (`IxOS.RtM`, modeled on `IxCC.Sys.Prog` with `Monad`, `LawfulMonad`,
productive `loop`, static `UsesOnly` confinement, and `IxOS.RtMBridge.stepRtM` executing
directly on `MonitorState.step`).

### 2.4 Position-Independent `.ixsip` Image & Load-Time `rel32` Patching

- **Canonical pre-relocation bytes (`canonicalImageBytes`)**: Contains the 76-byte fixed header
  (`"IXSP"` magic, `version = 1`, `isa`, `policy`, `initOffset`, `minStackBytes`, `envRoot`,
  section counts) followed by `.text`, `.rodata`, strictly sorted non-overlapping `relocs`,
  first-order `boundaryTypes`, and multi-entrypoint `entries`. Every stub call in `.text` is
  encoded as the canonical 5-byte placeholder `E8 00 00 00 00` (`call rel32`).
- **Proof independence from `loadBase`**: `codeHash = BLAKE3(canonicalImageBytes)` deliberately
  excludes the `AdmissionProof` envelope and depends on zero load-time addresses, so one proof
  remains valid at any `loadBase` in the 2 GiB code window on any compatible machine.
- **Load-time patch (`patchImageText`)**: While newly mapped `.text` pages are `RW`, the tender
  checks `validateImage`, confirms `E8 00 00 00 00` at every `StubReloc`, checks that
  `stubAddr - (loadBase + off + 5)` fits in signed `Int32`, writes **only** bytes
  `[off + 1 .. off + 4]`, and immediately flips pages to `PROT_READ | PROT_EXEC` (W^X).

### 2.5 Tagged `AdmissionProof` & Content-Addressed Admission Cache

| Tag | Variant | When Used | Cached? |
| --- | --- | --- | --- |
| `0` | `.devUnsigned` | Stage 1 prototyping (`allowDevUnsigned = true` only; refused in prod) | **Never** (prevents dev→prod cache pollution) |
| `1` | `.recheckCert` | Local / trusted-source builds via strict RFC 8032 Ed25519 attestation (`IxOS.AdmissionVerify`, `"IXOS-RECHECK-V1"` bound to `(pinnedVkHash, codeHash, claim)`) | Yes, keyed by `(codeHash, pinnedVkHash, isa, policy)` |
| `2` | `.starkProof` | Untrusted remote binaries via pinned EP1 STARK verifier (`vkHash == pinnedVkHash` + claim `codeHash` binding; fails closed unless `--stark-verifier` accepts) | Yes, keyed by `(codeHash, pinnedVkHash, isa, policy)` |

- **Production Ed25519 / STARK admission (`IxOS.AdmissionVerify`, `ixos-compile`, `ixosd`, `ixosd-native`)**:
  `ixos-compile keygen <seedHex64>` prints the pinned Ed25519 public key `Digest`,
  `ixos-compile pack --sign-recheck <seedHex64>` signs `.recheckCert` envelopes (and
  `--stark-proof <vkHex64> <claimFile> <proofFile>` attaches `.starkProof` envelopes), and
  both `ixosd --pinned-vk <hex64> [--stark-verifier <path>]` and zero-libc
  `ixosd-native --pinned-vk <hex64>` (`ed25519_mini.c` + `NativeMonitor.admitImageFastConst`)
  enforce production admission fail-closed with zero `--dev-allow-unsigned`.

- **In-RAM cache (zero extra trust assumptions)**: Both `AdmissionCache` and
  `MonitorState.codeModules` (`findCodeByHash?`) deduplicate by `codeHash`. Spawning 10,000
  instances of the same `.ixsip` checks the proof once and maps one shared `RX` copy of `.text`.
- **Authenticated persistent cache (Stage 3)**: Persisting `AdmissionCache` across reboots uses
  the exact same `(codeHash, pinnedVkHash, isa, policy)` key authenticated under a runtime-only
  MAC/signing key (or read-only dm-verity/TPM-sealed store) so disk tampering cannot forge
  admission.

### 2.6 How the Living Runtime Is Implemented (Two-Half Architecture)

The living runtime binary (`ixosd` → bare-metal IxOS) splits into **two halves** so there is
never an unverified shadow copy of the OS logic:

- **Part A — Verified Monitor Core (Pure Ix, `IxOS/`):** `MonitorState.step`, `MemPool`,
  `ChannelTable`, `SchedState`, and `Format` (`decodeImage` / `patchImageText` / `admitImage`).
  - *Stage 1 (implemented in `IxOSDaemon/`):* compiled by the host Lean 4 compiler and executed
    on a single-owner Monitor reactor thread (`IxOSDaemon.Main`) — `ixosd` runs the exact proved
    monitor from day one with zero unverified shadow state machine.
  - *Stage 2:* compiled directly by `IxCC` (`ixosd-native`, zero host Lean 4 runtime, zero libc).
- **Part B — Minimal Swappable Platform Tender (`IxOS/tender/` — C11 + ~165 LOC x86-64 GAS):**
  Implements only the five low-level mechanisms pure Lean cannot emit:
  1. **2 GiB W^X Code Window (`mmap` / `mprotect`)**: fixed `RX` trampoline table for the 17
     `StubId`s at `[windowBase .. windowBase + 4 KiB)`, followed by page-aligned `RX` `.text`
     + `R` `.rodata` slices for each admitted `CodeModule`.
  2. **Stub Trampolines & Coroutine Context Switch (`IxOS/tender/trampoline.S`)**: saves all
     14 SIP GPRs (`SipFrame`) on the SIP stack, reads worker-private initial-exec TLS
     `ixos_tls_worker` (never from SIP-writable `ctx`!), switches to the worker's monitor
     stack, and submits the stub RPC to Part A.
  3. **SIP Context Block (`r15 = ctx`, exact `IxCC.Rt.Layout` compatibility)**: `ctx - 48`
     `stackBudget`, `ctx - 40` `bump`, `ctx - 32` `limit`, `ctx - 24` `regionBase`,
     `ctx - 16` `fuelRemaining`, `ctx - 8` `slabChainHead` (intrusive list of dynamically
     allocated 64 KiB extra slabs).
  4. **Shared Slab Pool (`mmap` + `mprotect`)**: real 64 KiB slabs flipped `PROT_READ` on
     `freezeSlab`, `PROT_NONE` while `.inTransit`, and scrubbed to zero before reuse.
  5. **One-Thread-Per-Core M:N Workers & Control Plane (`IxOS/tender/tender.c`)**: $K$ OS
     pthreads pinned via `sched_setaffinity` (defaulting to `sysconf(_SC_NPROCESSORS_ONLN)`),
     plus a Unix domain socket control server driven by `ixosctl`.
  - *Stage 3 (bare metal):* swap **only** Part B for a KVM / x86-64 Ring-0 tender
    (4-level page tables, APIC SMP, VirtIO rings) over `IxCC.Ring0.UpperHalf`.

### 2.7 Pure-Ix Filesystem & Persistent Storage Architecture (100% Pure-Ix SIP FS + §2.7 BLAKE3 `StoreCap` Implemented)

To preserve zero ambient authority, single-address-space memory safety, and backend
flexibility, IxOS deliberately avoids both a POSIX ambient `/` tree in the Monitor Core
and raw persistent-memory (`mmap`-of-live-pointers) storage:

- **100% Pure-Ix Filesystem SIPs (FS-agnostic Monitor, native `IxCC` ABI, zero C):** Normal SIPs
  have no kernel filesystem syscalls; they talk over zero-copy typed IPC channels (`FsReq` /
  `FsResp`, pinned by their real α-invariant 256-bit Ix 0.6.0 B2M16 hashes in `IxOS.Fs`, `IxOS.Abi`,
  and `IxOS/tender/ixos_fs_abi.h`) using the native `IxCC` heap cell layout directly (root cell
  at slab offset `640`, `rc = INT32_MIN` on `PF_R` frozen slabs), so **100% pure-Ix SIPs**
  (`ixcc --ixos --replay-only`) and C SIPs speak the exact same wire ABI with zero serialization.
  Three formally verified pure-Ix FS server actors (`IxOS.FsServer`, sharing `IxOS.FsCore` +
  `IxOS.FsProof`) run live:
  1. **`runLinuxFsActor` (`linuxFsAddr`)**: 100% pure-Ix Stage 1 host-mount Linux FS driver SIP
     holding the Monitor's unique `fsMountHolder` `IoCap` (`--mount <host_dir>` via Linux
     `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS)` in `tender.c`;
     Stage 3 swaps only the tender hook for VirtIO-blk / NVMe DMA). All other SIPs calling
     host-FS `ixos_io` ops receive `-EPERM`, and duplicate `grantFsMount` attempts fail closed
     (`grantFsMount_unique`, `fsMount_revoked_on_exit`, `fsMount_revoked_on_kill`).
  2. **`runMemFsActor` (`memFsAddr`)**: 100% pure-Ix full writable in-memory capability VFS SIP
     with **zero `IoCap` and zero Linux syscalls** (CRUD, sorted `readdir`, nested RO/RW
     `DirCap` attenuation, and hardware zero-copy `PF_R` page caching).
  3. **`runMockFsActor` (`mockFsAddr`)**: 100% pure-Ix read-only overlay MockFS SIP for
     per-process FS virtualization (`run ix-read --mock`).
- **Hard RAM ↔ Disk safety boundary (bytes on disk, zero-copy `PF_R` page cache in RAM):**
  - *Storage layer (bytes + attenuated `DirCap`s):* Disk stores **pointer-free, copy-on-write
    atomic byte files** (`IXOS_FS_O_ATOMIC` temp-file + `renameat` replacement) beneath
    **capability-scoped directories** (`DirCap` with proved path confinement, monotonic RO/RW
    attenuation, and zero `..`/symlink escape in `IxOS.FsProof`).
  - *Zero-copy `PF_R` Page Cache:* Both `runLinuxFsActor` and `runMemFsActor` seal read
    responses via `freezeVal` into immutable `FrozenArena` (`PF_R`) native-`IxCC` `FsResp.okBytes`
    slabs keyed by `(hostPath, offset, reqLen, fileSize, mtime)` and forward the exact same
    physical `PF_R` pointer across concurrent Ix or C client SIPs—and directly into
    `EntryKind.pure` Ix functions (`IxFsMod.analyzeResp`)—with zero disk reads and zero copies
    (invalidated automatically on write/unlink/rename, with proved coherency & bounds in
    `IxOS.FsProof`).
  - *§2.7 BLAKE3 Content-Addressed `StoreCap` & Typed-Object `PF_R` Persistence (`IxOS.Blake3`,
    `IxOS.ObjectStoreCodec`, `IxOS.ObjectStore`, `IxOS.ObjectStoreProof`):* Layered cleanly over
    any `DirCap` over pinned α-invariant `StoreReq` / `StoreResp` IPC, `runObjectStoreActor`
    wraps `(typeAddr, payload)` in a pointer-free canonical `IXOB` v1 wire envelope, hashes it
    with 100% pure-Ix single- & multi-chunk **BLAKE3-256** (`IxOS.Blake3`), persists atomically
    (CoW) as `<hex64>.ixob` (proved traversal-free via `blobFileNameBytes_isValidRel`), and
    materializes verified blobs into a warm zero-copy `PF_R` cache. On cold reads, disk
    bit-flips/tampering fail closed with `errCorrupt (74)` and schema `typeAddr` mismatches fail
    closed with `errTypeMismatch (71)` (proved unconditionally in `IxOS.ObjectStoreProof`).
- **Zero-`SipId` delegation & multi-client multiplexing:** `MonitorState.step (.openChanToPeer ...)`
  (`ixos_open_chan_peer`) lets pure-Ix FS SIPs mint attenuated `(subReq, subResp)` channel pairs
  to callers without ever exposing either SIP's `SipId`; `MonitorState.step (.recvAny ...)`
  (`ixos_ipc_recv_any`) multiplexes N client channels with zero busy-wait; and transferable
  channel endpoints (`.chanSend` / `.chanRecv`) let a Shell or client SIP hand attenuated
  `DirCap`s—or swap in `memFsStep`/`mockFsStep`/`objectStoreStep`—to any child SIP at `spawnEntry`.

### 2.8 Networking Architecture (Stage 1 Linux Sockets + Stage 2A–2D Pure-Ix Services + Stage 3 Wire Stack)

IxOS Networking follows the exact same zero-ambient-authority, Driver-as-SIP model as IxOS FS:

- **Network Driver as an isolated SIP (`netHolder` + `SlabOwner.netDma`):** Normal SIPs have zero
  socket syscalls and zero ambient network access. Only **one** isolated driver SIP holds the
  Monitor's unique `netHolder` `IoCap` (`MonitorReq.grantNetDriver`, enforced unique and
  auto-revoked on exit/kill with full `.netDma` reclamation in `IxOS.Proof`). All other SIPs
  calling `IXOS_IO_NET_*` or `IXOS_IO_NET_PIN_SLAB`/`UNPIN_SLAB` fail closed with `-EPERM`.
- **Zero-race NIC DMA slab pinning (`SlabOwner.netDma`):** `pinSlabForNet` transitions a
  driver-owned private slab to `.netDma owner cls ring` (`PROT_READ` hardware protection blocking
  CPU writes while allowing zero-copy TX reads), and `unpinSlabFromNet` (or `netHolder`
  exit/kill via `reclaimNetDma`) restores live owners to `.sipPrivate` or reclaims dead owners
  to `.free` (`pinSlabForNet_revokes_cpu_write`, `unpinSlabFromNet_restores_owner`).
- **Attenuated `NetCap` delegation & native `IxCC` ABI (`IxOS.Net`, `IxOS.NetResolver`, `IxOS.NetCrypto` / `ixos_net_abi.h`):**
  Clients speak native `IxCC` `NetReq`/`NetResp` (IPv4 + IPv6 tags `0..16`/`0..10`),
  `DnsResolveReq`/`DnsResolveResp`, and `TlsProxyReq`/`TlsProxyResp` cells pinned by their
  **real α-invariant 256-bit Ix 0.6.0 B2M16 hashes**. Each client channel pair is bound to a
  `DualStackPolicy` (`allowTcpConnect`, `allowTcpListen`, `allowUdp`, `allowExternal`,
  `allowIpv6`, `[portMin, portMax]`, `maxSockets`, `maxBytesPerWindow`, `idleTimeoutTicks`),
  explicitly blocking IPv4-mapped `::ffff:` bypasses (`IPV6_V6ONLY = 1`). Clients mint strictly
  narrower child `NetCap`s via `NetReq.mintCap` + `ixos_open_chan_peer` with zero `SipId`
  disclosure; any amplification fails closed (`-EPERM`, proved in
  `NetPolicy.canMint_non_amplification` and `DualStackPolicy.canMint_non_amplification`).
- **Event-driven epoll, zero-copy RX/TX DMA & isolated Stage 2A–2C service SIPs:**
  - `tender.c` maintains a zero-libc `epoll_create1`/`epoll_ctl`/`epoll_wait` readiness set
    (`IXOS_IO_NET_EPOLL_WAIT`), dual-stack `IPV6_V6ONLY` sockets, and slab-bounded
    `IXOS_IO_NET_RX_DMA_RECV`.
  - **100% Pure-Ix Isolated DNS Resolver SIP (`IxOS.NetDnsActor` / `IxDnsServiceApp.lean`, replacing `dns_resolver_sip.c`)**:
    compiled zero-C / zero-`NatLib` via `ixcc --ixos --replay-only`; holds only an attenuated
    UDP `NetCap`, maintains a verified bounded TTL `IxDnsCache`, and fails closed on RFC 1035
    compression loops (`self` and 2-node mutual cycles).
  - **100% Pure-Ix Isolated AEAD + BLAKE3 Crypto Proxy SIP (`IxOS.NetCryptoActor` / `IxCryptoServiceApp.lean`, replacing `noise_proxy_sip.c`)**:
    compiled zero-C / zero-`NatLib` via `ixcc --ixos --replay-only`; runs verified RFC 8439
    ChaCha20 + 5×26-bit limb Poly1305 AEAD with monotonic 64-bit nonces (replay/tamper
    rejection, zero-truncation buffered `rxPending` remainder) and pure-Ix BLAKE3-verified
    remote `.ixsip` fetch before `stageCodeChunk` / `ixos_load_code` admission, isolating all
    key material from application SIPs.
  - **100% Pure-Ix Zero-`IoCap` Virtual Switch SIP (`IxOS.NetVirtActor` / `IxVirtNetApp.lean`, replacing `virt_net_sip.c`)**:
    compiled zero-C / zero-`NatLib`; multiplexes dual-stack IPv4/IPv6 loopback TCP + UDP
    clients via `recvAnyChan` (`tag 28`) and non-amplifying `openChanPeer` (`tag 29`) with
    bounded TCP `rxQueue` backpressure (`maxTcpRxBytes = 16384`), automatic `ECONNRESET`
    socket reclamation, and zero `netHolder` / zero OS sockets.
- **Stage 2C Interactive Shell Networking (`IxOS.Shell`):**
  Backward-compatible optional `NetCap` discovery via `getExtChans` (`ch2`/`ch3`, zero impact
  on legacy FS-only sessions): adds `net-caps`, `http-get <port> <path>`, `dns <host> [port]`
  (reusing the Shell's held `NetCap` + RFC 1035 codec), `fetch-run <port> <expectedHash64>
  <entryHash64>` (chunk-invariant streaming `IxOS.NetBlake3` verification before Monitor
  admission), and TCP `pipe` stages `ix-tcp-src <port>` / `ix-tcp-sink <port>`.
- **Stage 2D Verified BLAKE3, X25519, SHA-512, Ed25519, Noise_IK/XX & Production Admission (`IxOS.NetBlake3`, `IxOS.NetAsymCrypto`, `IxOS.NetHandshake`, `IxOS.AdmissionVerify`):**
  Pure-`Init` (standard axioms only) BLAKE3-256 (standard, multi-chunk Merkle, keyed MAC,
  two-pass KDF), RFC 7748 X25519 ECDH (with fail-closed all-zero point rejection), FIPS 180-4
  SHA-512, RFC 8032 Ed25519 (strict canonical `y < p` and `S < L` enforcement), full
  `Noise_IK` & `Noise_XX` handshakes over `25519_ChaChaPoly_BLAKE3` with 128-byte Ed25519
  `PeerIdentityCert` pinning, Noise §4.2 symmetric key ratcheting (`rekeyKey`/`rekeyBoth`),
  end-to-end `Noise_IK` (+ rekey) → `NetCrypto.admitRemoteModule` composition, and production
  Ed25519 `.recheckCert` / `.starkProof` claim-binding verification.
- **Stage-3-ready verified wire codecs & virtual NIC stack (`IxOS.NetPacket`, `IxOS.Net`, `IxOS.NetDns`, `IxOS.NetResolver`, `IxOS.NetCrypto`, `IxOS.NetStack`):**
  Pure-`Init` IPv4/IPv6/CIDR, Ethernet II, RFC 1071 Internet checksum (with self-verification),
  IPv4/IPv6/UDP/TCP/ARP wire codecs, UDP-over-IPv4/IPv6 encapsulation, RFC 1035/3596/6891 DNS
  (`A`/`AAAA`/`CNAME`/`EDNS0 OPT`) with compression-loop rejection, RFC 9293 TCP lifecycle FSM,
  HTTP/1.1 framing, RFC 8439 ChaCha20-Poly1305 AEAD (official RFC test vectors proved), and an
  executable Stage-3 virtual NIC/ARP/CIDR-router/wire-TCP-handshake/L2-switch stack proved
  lossless, fail-closed, and unicast-isolated under standard axioms only.
- **100% pure-Ix network actors & zero-kernel virtualization (`IxNetApps.lean`, `IxVirtNetApp.lean`):**
  Pure-Ix TCP/HTTP/1.1/UDP/Stream/DNS/Crypto actors compile via `ix` → `ixcc --ixos --replay-only`
  (zero C, zero `NatLib`), and the exact same compiled client binaries run unchanged against either
  `linux_net_sip.c` or the unprivileged pure-Ix virtual switch `IxVirtNetApp.lean` (`virt_net_sip.c`,
  zero `netHolder`, zero OS sockets).

### 2.9 Vendor-Agnostic GPU Compute Architecture (Stages 1–3)

IxOS GPU compute applies the same isolated-driver, zero-DMA-UAF, capability-attenuated design:

- **Isolated GPU Driver SIP (`gpuHolder` + `SlabOwner.gpuDma`):** Only **one** driver SIP holds
  the Monitor's unique `gpuHolder` `IoCap` (`MonitorReq.grantGpuDevice`, enforced unique and
  auto-revoked on exit/kill with full `.gpuDma` reclamation in `IxOS.Proof`). Both
  `pinSlabForGpu` and `unpinSlabFromGpu` require the caller to be the live `gpuHolder`
  (`pinSlabForGpu_non_holder_refused`, `unpinSlabFromGpu_non_holder_refused`,
  `non_holder_no_gpu_dma_ops`); pinned slabs transition to `.gpuDma` (`PROT_READ` hardware
  protection, zero CPU write races, zero DMA UAF).
- **Portable `"IXGP"` v1/v2 Compute IR & Multi-Vendor Codegen (`IxOS.GpuIR`, `IxOS.GpuPoseidon2`, `IxOS.GpuSpirv`, `IxOS.GpuPtx`, `IxOS.GpuAmd`):**
  Clients submit statically validated `"IXGP"` v1/v2 bytecode kernels (including v2 `Workgroup`
  LDS, barriers, bounded loops, BabyBear Montgomery multiplication, 16-pt Radix-2 NTT/INTT,
  LDS tree reduction, 4×4 MatMul, and width-8 BabyBear Poseidon2 Merkle layers) lowered cleanly
  to SPIR-V 1.3, NVIDIA PTX 8.0, AMD AMDGCN LLVM IR + 64-byte HSA AQL packets, or the 4-core
  parallel SIMT CPU executor (`gpu_simt_worker_main`).
- **Command-Batch Residency, Sub-Context Attenuation & VRAM Quota Conservation (`IxOS.GpuQueue`, `IxOS.GpuQueueProof`, `IxOS.GpuHw`):**
  `GpuQueueState.step` enforces cross-context buffer isolation, in-flight buffer pin protection
  against VRAM UAF, monotonic timeline fences, non-amplifying sub-context capability flags, and
  strict parent-to-child VRAM quota deduction/restoration (`step_preserves_totalQuotaBytes`,
  `mintSubCtx_conserves_quota`, `runTrace_no_quota_amplification`), paired with verified AMD PM4,
  NVIDIA Pushbuffer/GPFIFO, and VirtIO-GPU 3D/Venus packet codecs (`IxOS.GpuHw`).
- **Pure-Ix GPU Client Actors & 64 KiB `OWNED` Bulk DMA (`IxOS.Gpu` / `ixos_gpu_abi.h`):**
  `GpuReq`/`GpuResp` are pinned to their real α-invariant 256-bit Ix 0.6.0 B2M16 hashes,
  supporting multi-chunk `PF_R` streaming, device-side `fillBuf`/`copyBuf`, 64 KiB zero-copy
  `OWNED` slab bulk DMA (`dmaOpen`/`dmaUpload`/`dmaDownload`), and 4-core SIMT sharding.

---

## 3. Staged Roadmap ("Eating Linux From the Inside Out")

| Stage | Deliverable | Status |
| --- | --- | --- |
| **Stage 0** | Pure-Ix `IxOS` monitor state machine (`Types`, `Memory`, `Ipc`, `Scheduler`, `Monitor`), `.ixsip` wire codec / `rel32` patcher / admission cache (`Format`), `RtM` monad, and machine-checked proofs (`Proof`, `FormatProof`, `RtMBridge`) | **Implemented** (`IxOS/IxOS/`) |
| **Stage 1** | `.ixsip` compiler & optional standalone static Linux ELF64 emitter (`ixos-compile`), plus living multi-core runtime daemon (`ixosd`, 1 worker pthread per CPU core, cooperative M:N scheduling, 2 GiB W^X code window, hardware `mprotect` slabs, zero-copy typed IPC) + control CLI (`ixosctl`) backed directly by the verified Lean `MonitorState.step` | **Implemented** (`IxOS/IxOS/{ElfPack,StandaloneElf}.lean`, `IxOS/IxOSCompile/`, `IxOS/IxOSDaemon/`, `IxOS/IxOSCtl/`, `IxOS/tender/`, `IxOS/demos/`) |
| **Stage 2** | Compiler-inserted op-weighted fuel/yield safepoints & dynamic multi-slab refill (`IxCC.X86.FuelSafepoint`, `ixcc compile --ixos-fuel` / `--ixos-slab` / `--ixos`, XMM context save + `--fuel-quantum` debt-carry + live actor boundary compaction in `ixosd`), direct `.ixsip` emission in `IxCC` (zero Linux `syscall` shell), canonical cross-SIP type ABI validator in `CompileClaim`, and native `Ring0Sip` admission | **In Progress** (`--ixos-fuel`, `--ixos-slab`, `--ixos` live!) |
| **Stage 3** | Pinned EP1 STARK verifier admission SIP + authenticated persistent admission cache, then swap the Linux-syscall tender for a KVM/VirtIO/bare-metal x86-64 Ring-0 tender over `IxCC.Ring0.UpperHalf` — zero Linux | Planned |

---

## 4. Modules & Proved Guarantees

| Module / Binary | Contents |
| --- | --- |
| `IxOS.Types` | 256-bit `Digest` (`4 × UInt64`), IDs, `PrincipalId` / `Account`, explicit per-SIP capabilities (`SipCap`, `SipCap.rootAccountCaps`, `SipCap.ofMask`/`toMask`, `MonitorStats`, typed capability tokens), multi-entrypoint `EntryKind` / `ParamSpec` / `EntrySpec` / `SpawnArg`, 71-class size table, `CodeModule`, `Payload` |
| `IxOS.Format` | Multi-entrypoint `.ixsip` binary codec (`encodeImage`/`decodeImage`), structural validator (`validateImage` with pure-module stub restriction), load-time `call rel32` patcher (`patchImageText`), tagged `AdmissionProof`, and `AdmissionCache` (`admitImage`) |
| `IxOS.HeapAbi` | Verified `IxCC` cross-SIP heap boundary ABI (`objectsStartOffset = 640`, `immortalRc = 0x80000000`, `sealImmortalHeader_*` proofs, fail-closed `validateSlabGraph` / `sealSlabGraph` ensuring slab-containment and zero-write `PF_R` frozen sharing) |
| `IxOS.Fs` | Reusable pure-Ix capability filesystem client library (`FsReq`/`FsResp` pinned to real α-invariant 256-bit Ix 0.6.0 B2M16 hashes `fsReqTypeHash`/`fsRespTypeHash`, explicit `DirCap` handle, `TextStats` with proved chunk-boundary invariance `updateList_append` and lossless bit-packing `unpack_pack`, multi-chunk `splitChunks`/`repeatBytes`, and reusable `runFsActor` driver supporting single-RPC, atomic/multi-chunk `writeAll`, multi-chunk `PF_R` streaming `readStatsAll`, and zero-copy `callPure`) |
| `IxOS.NetPacket` | Stage-3-ready verified wire-format packet parser/encoder & RFC 1071 checksum library (IPv4/IPv6 `Ipv6Addr`/`Cidr6`, Ethernet II, one's-complement checksum self-verification + RFC 1071 vector, IPv4/IPv6/UDP/TCP/ARP headers, and end-to-end `decapsulateUdpIpv4_encapsulateUdpIpv4` + `decapsulateUdpIpv6_encapsulateUdpIpv6` with RFC 8200 zero-checksum rejection) |
| `IxOS.Net` | Native-`IxCC` dual-stack capability networking protocol (`NetReq`/`NetResp` pinned to real α-invariant 256-bit Ix 0.6.0 B2M16 hashes), explicit `NetCap`, `NetPolicy` non-amplification & confinement proofs, RFC 9293 TCP FSM, HTTP/1.1 framing & zero-`NatLib` pure-Ix HTTP/multi-chunk `recvAll` helpers (`buildHttpGetBytesChecked_rejects_crlf`) |
| `IxOS.NetDns` | Verified RFC 1035/3596/6891 DNS wire codec & compression-loop-safe parser (`DnsHeader`/`DnsFlags`, `DnsName` strict backward-pointer & 255B bounds, `A`/`AAAA`/`CNAME`/`EDNS0 OPT`, `decodeDnsNameAt_rejects_any_two_cycle`, `decodeDnsMessage_mkAaaaResponse`, `decodeDnsMessageWithEdns0_encodeDnsMessageWithEdns0`) |
| `IxOS.NetResolver` | Stage 2A `DualStackPolicy` (IPv4 + IPv6 + `::ffff:` bypass defense + bandwidth/packet quotas + idle timeouts), real Ix 0.6.0 B2M16-pinned `DnsResolveReq`/`DnsResolveResp`, and bounded verified TTL `DnsCache` |
| `IxOS.NetCrypto` | Stage 2B formally verified RFC 8439 ChaCha20 + Poly1305 + `AEAD_CHACHA20_POLY1305` (official §2.3.2/§2.5.2/§2.8.2 Sunscreen vectors proved), replay-proof monotonic-nonce `SecureChannelState`, real Ix 0.6.0 B2M16-pinned `TlsProxyReq`/`TlsProxyResp`, and authenticated remote `.ixsip` admission `admitRemoteModule` |
| `IxOS.NetBlake3` | Stage 2C/2D pure-Ix zero-`NatLib` BLAKE3-256 (standard, multi-chunk binary Merkle tree, `KEYED_HASH` MAC, two-pass `DERIVE_KEY` KDF, exact little-endian `Digest` ABI agreement with `blake3_mini.c`; official empty/`"abc"`/65B/1025B/2049B/keyed/KDF vectors proved) |
| `IxOS.NetAsymCrypto` | Stage 2D formally verified RFC 7748 X25519 ECDH (`x25519Checked` with universal zero-point rejection), FIPS 180-4 SHA-512, and RFC 8032 Ed25519 digital signatures (strict canonical `y < p` and `S < L` malleability rejection, RFC 7748 §5.2/§6.1, FIPS 180-4, and RFC 8032 §7.1 TEST 1/2 vectors proved) |
| `IxOS.NetHandshake` | Stage 2D formally verified `Noise_IK_25519_ChaChaPoly_BLAKE3` & `Noise_XX_25519_ChaChaPoly_BLAKE3` handshakes, 128-byte Ed25519 `PeerIdentityCert` pinning, Noise §4.2 symmetric key ratcheting (`rekeyKey`/`rekeyBoth`), and end-to-end `Noise_IK` (+ rekey) → `NetCrypto.admitRemoteModule` composition + non-vacuity witness |
| `IxOS.AdmissionVerify` | Stage 2D production cryptographic `.ixsip` admission verification: strict RFC 8032 Ed25519 `.recheckCert` (`"IXOS-RECHECK-V1"` bound to `(pinnedVkHash, codeHash, claim)`), fail-closed `.starkProof` claim-binding (`verifyStarkClaimBinding`), and `admitImage_recheckEd25519_prod_vector` end-to-end admission/tamper/cache proof |
| `IxOS.NetDnsActor` | Stage 2C 100% pure-Ix zero-`NatLib` isolated RFC 1035/3596 DNS Resolver SIP (`runPureDnsResolverActor`, `demos/IxDnsServiceApp.lean`): wire codec with self/mutual compression-loop rejection, verified bounded TTL `IxDnsCache`, zero-UDP cache hits, and clean quit protocol |
| `IxOS.NetCryptoActor` | Stage 2C 100% pure-Ix zero-`NatLib` isolated AEAD + BLAKE3 Crypto Proxy SIP (`runPureCryptoProxyActor`, `demos/IxCryptoServiceApp.lean`): 5×26-bit limb Poly1305 + fast ChaCha20 matching `IxOS.NetCrypto` on RFC 8439 vectors, monotonic `txSeq`/`rxSeq` replay defense, zero-truncation buffered `rxPending` remainder (`cryptoSession_appRecv_buffers_remainder`), and pre-admission BLAKE3 hash pinning |
| `IxOS.NetVirtActor` | Stage 2C 100% pure-Ix zero-`NatLib`, zero-`IoCap` virtual switch SIP (`runPureVirtNetActor`, `demos/IxVirtNetApp.lean`): dual-stack loopback TCP + UDP switch with `recvAnyChan` (`tag 28`)/`openChanPeer` (`tag 29`), external/`::ffff:` confinement, `mintCap` non-amplification, bounded TCP `rxQueue` backpressure (`virtTcp_send_backpressures_full_rxQueue`), and `ECONNRESET` owner socket cleanup |
| `IxOS.NetStack` | Executable Stage-3 verified Virtual NIC, ARP table/responder, longest-prefix-match CIDR router (`RouteTable.lookup_longest_prefix`), policy-gated UDP demux (`udp_end_to_end_delivery`), parametric & concrete 3-packet wire TCP handshake (`tcp_wire_handshake_end_to_end`), and L2 `VirtualSwitch` port isolation (`unicast_isolation`) |
| `IxOS.Abi` | Shared cross-SIP pure-Ix wire types & pinned real α-invariant 256-bit Ix 0.6.0 B2M16 hashes: immediate-safe `Hash256` (`8 × 32-bit` lanes, zero big-Nat in `IxCC`), `StreamConfig` (`file \| pattern \| pair`), `DynSpawnArg`, native `CatalogReq`/`CatalogResp`/`CatalogEntry`, capability masks + `StewardReq`/`StewardResp`, §2.7 `StoreReq`/`StoreResp` (`errCorrupt`, `errTypeMismatch`), and unified coreutils (`0x0000a701`/`0x0000a702`) + networking (`0x0000a801`/`0x0000a802`) entrypoint hashes |
| `IxOS.FsAbi` | Extended `ixos_actor_entry` event (`evTag 0..7`) & step (`tag 0..38`, adding `recvAnyChan`, `openChanPeer`, `freezeVal`, host-FS `fsMountHolder` I/O ops, and `getChanId`) ABI plus shared zero-`NatLib` byte/string/hex utilities |
| `IxOS.Blake3` | 100% pure-Ix, `Init`-only, zero-`NatLib` single- & multi-chunk BLAKE3-256 (`blake3Bytes`, `blake3ByteArray`, `blake3Digest`) using 32-bit masked `UInt64` lanes with kernel-proved official vectors (`""`, `"abc"`, 64B, 65B, 1024B, 1025B, 2049B) and 32-bit lane bounds (`blake3Bytes_lanes_lt_2p32`) |
| `IxOS.FsCore` | Verified zero-`NatLib` pure-Ix filesystem core shared by all pure-Ix FS SIPs: strict path validation & prefix confinement (`isValidRelBytes`, `resolveUnderPrefix`), 32-slot `MountCap` table with monotonic RO/RW attenuation (`mintAttenuatedCap`), bounded 16-entry `PF_R` `PageCacheEntry` cache (`lookupCache`, `insertCache`, `invalidatePath`), and full writable in-memory capability VFS (`MemFsTree`, sorted `memReaddir`, `memFsDispatch`) |
| `IxOS.FsServer` | 100% pure-Ix FS server actors compiled via `ixcc --ixos --replay-only` (ZERO C, ZERO `NatLib`): `runLinuxFsActor` (drop-in host-mount `--mount` driver SIP replacing `linux_fs_sip.c` with hardware `PF_R` page cache), `runMockFsActor` (replacing `mock_fs_main`), and `runMemFsActor` (full writable zero-syscall VFS SIP with `DirCap` attenuation and `PF_R` page cache) |
| `IxOS.FsProof` | 36 machine-checked theorems directly on executed `IxOS.FsCore` functions (standard axioms only): `isValidRelBytes_no_dotdot`, `resolveUnderPrefixBytes_prefix_confined`, `resolveUnderPrefix_rejects_traversal`, `mintAttenuatedCap_monotonic_ro`, `mintAttenuatedCap_never_root`, `invalidatePath_clears_all`, `insertCache_bounded`, `lookupCache_after_insert`, `memFsDispatch_ro_preserves_tree`, `memFs_write_atomic_read_roundtrip`, `sortDirEntries_sorted` |
| `IxOS.ObjectStoreCodec` | Zero-`NatLib` pointer-free canonical `IXOB` v1 wire codec (`encodeEnvelopeBytes`, non-wrapping `listHasLenU64`-guarded `decodeEnvelopeBytes`), `blobFileName`, `verifyEnvelopeWith`, bounded warm `PF_R` `StoreCacheEntry` cache, and 26 machine-checked codec/cache theorems (`decodeEnvelopeBytes_encodeEnvelopeBytes`, `decodeEnvelopeBytes_payload_le`) |
| `IxOS.ObjectStore` | 100% pure-Ix §2.7 BLAKE3 `StoreCap` & typed-object `PF_R` persistence SIP (`verifyEnvelope`, `runObjectStoreActor`) plus pure-Ix zero-C E2E clients (`runStoreDemoClientActor`, `runMemFsDemoClientActor`) |
| `IxOS.ObjectStoreProof` | Machine-checked §2.7 BLAKE3 `StoreCap` & confinement theorems (standard axioms only): `verifyEnvelope_blake3_accepts_honest`, `verifyEnvelope_blake3_rejects_bitflip`, `verifyEnvelope_blake3_rejects_type_mismatch`, unconditional `verifyEnvelope_blake3_ok_implies_authentic`, `blobFileNameBytes_isValidRel`, and kernel-checked bit-flip & schema-mismatch non-vacuity witnesses (`witness_bitflip_rejected`) |
| `IxOS.Steward` | 100% pure-Ix zero-ambient-authority **Steward SIP** (`runStewardActor`), confined client (`runStewardClientActor`), and adversarial rogue-capability actor (`runRogueCapActor`) compiled via `ixcc --ixos --replay-only` with zero C and zero `NatLib` |
| `IxOS.Json`, `IxOS.JsonProof` | Pure-Ix zero-`NatLib` RFC 8259 JSON AST/parser/serializer (`maxJsonDepth := 32`, RFC 3629 UTF-8 + `\uXXXX` surrogate pairs, duplicate-key & unescaped-control rejection) with 33 machine-checked proofs (`unescapeJsonStrBytes_escapeJsonStrBytes`, `parseJson_encodeJson_str_all`, `parseNum_mag_lt_2p63`) |
| `IxOS.AgentEdit` | Pure-Ix zero-`NatLib` surgical editing & code inspection (`applyEdit`, atomic overlap-rejecting `applyMultiEdit`, UTF-8 `bytesToString`, `sliceLines`, `grepLines`, `formatLineDiff`, `isSafeRelPath`/`isSafeDirPath`) with 20 machine-checked proofs |
| `IxOS.AgentProto` | First-order cross-SIP `LlmReq`/`LlmResp` (Ix 0.6.0 B2M16 hashes pinned in `IxOS.Abi`), OpenAI `/v1/chat/completions` JSON codec (stringified + Ollama direct object args), CR/LF/NUL-guarded HTTP/1.1 POST framing, and RFC 9112 chunked decoder with 20 machine-checked proofs |
| `IxOS.Agent` | 100% pure-Ix capability-confined AI coding agent SIP (`runAgentActor`, `demos/IxAgentApps.lean`, `capMask = 0`, explicit `DirCap` + `NetCap`, 7 workspace tools, autonomous multi-step loop) with 10 machine-checked proofs (`takeChunk_append`, pre-FS traversal rejection, zero-write on ambiguous edit) |
| `IxOS.GpuIR` | Vendor-agnostic portable SIMT compute kernel IR (`GpuOp` 27 opcodes, canonical `"IXGP"` v1/v2 LE codec `encodeKernel`/`decodeKernel` with v2 LDS `ldsLoadU32`/`ldsStoreU32`, `barrier`, and bounded `forBegin`/`forEnd` loops, fail-closed `validateKernel`, deterministic `execGrid`, prebuilt `vecAdd`/`saxpy`/`babyBearAdd`/`babyBearMontMul`/`babyBearNttButterfly`/`reduceSumKernel`/`matMulKernel`/`badRoWrite` kernels, BabyBear Montgomery multiplication `bbMontMul` & 16-pt Radix-2 NTT/INTT) with machine-checked `decodeKernel_encodeKernel`, `validateKernel_ro_immutable`, `validateLoops_unrollOps`, `execGrid_preserves_buf_{count,lengths}`, `bbMontMul_correct`, `babyBearMontMulKernel_lane_eq`, `babyBearNttButterflyKernel_lane_eq`, `babyBearNtt16_roundtrip_witness`, `reduceSumKernel_workgroup_eq`, and `matMulKernel_exec_eq` proofs |
| `IxOS.GpuPoseidon2` | Verified width-8 BabyBear **Poseidon2** cryptographic permutation (`R_F=8, R_P=13`, $x^7$ S-box `bbSbox7Mont` with `babyBear_sbox7_coprime` / `bbSbox7Mont_correct`, external/internal MDS `mdsExternal8_lt_prime` / `mdsInternal8_det_nonzero`, 2-to-1 `poseidon2Compress` / `merkleRoot`) plus verified 3,812B `"IXGP"` v2 compute kernels `poseidon2Perm8Kernel` & `poseidon2MerkleLayerKernel` proved exact via `poseidon2Perm8Kernel_exec_eq`, `poseidon2MerkleLayerKernel_exec_eq`, and `poseidon2MerkleLayerKernel_tree_witness` |
| `IxOS.GpuSpirv` | Pure-`Init` **SPIR-V 1.3** compute shader binary emitter (`emitSpirvWords`/`emitSpirvBytes`, `0x07230203` magic, `GLCompute`, `NonWritable` RO bindings, `OpArrayLength` bounds checks, plus `"IXGP"` v2 `Workgroup` LDS, `OpControlBarrier`, and structured `OpLoopMerge` bounded-loop lowering) with proved `emitSpirvWords_header` and `emitSpirvBytes_size` |
| `IxOS.GpuPtx` | Pure-`Init` **NVIDIA PTX 8.0** compute kernel emitter (`emitPtx`, `sm_80`, 64-bit addressing, bounds-checked `ld.global.u32`/`st.global.u32`, plus `"IXGP"` v2 `.shared` LDS `ld.shared.u32`/`st.shared.u32`, uniform `bar.sync 0` barriers, and structured bounded-loop lowering) with proved `emitPtx_starts_with_version` |
| `IxOS.GpuAmd` | Pure-`Init` **AMD AMDGCN / HSA AQL** backend: 64-byte `HsaAqlDispatchPacket` codec (proved `encodeAqlPacket_size = 64` and `decodeAqlPacket_encodeAqlPacket`) plus `amdgcn-amd-amdhsa` LLVM IR emitter (`emitAmdgcnIr`, lowering `"IXGP"` v1/v2 `addrspace(3)` LDS, `@llvm.amdgcn.s.barrier()`, and structured bounded loops directly to `gfx90a` AMDGCN `ds_write_b32`/`ds_read_b32`/`s_barrier` ISA) |
| `IxOS.GpuQueue` & `IxOS.GpuQueueProof` | Verified GPU command-batch, buffer residency, sub-context VRAM quota conservation, capability attenuation, and monotonic timeline fence state machine (`GpuQueueState.step`, `GpuQueueState.WellFormed`) with machine-checked theorems (`init_wellFormed`, `step_preserves_wellFormed`, `cross_ctx_buf_isolation`, `inflight_buf_free_rejected`, `subctx_monotonic_attenuation`, `timeline_fence_monotonic`, `revokeCtx_reclaims_unpinned`, `retireFence_reclaims_revoked_unpinned`, `step_preserves_totalQuotaBytes`, `mintSubCtx_conserves_quota`, `runTrace_wellFormed`, `runTrace_no_quota_amplification`, `concrete_lifecycle_witness`, `quota_conservation_witness`) |
| `IxOS.GpuHw` | Verified hardware GPU command packet codecs for AMD PM4 Type-3 (`packPm4Header`/`unpackPm4Header`, `emitPm4SetShReg`, `emitPm4DispatchDirect`, `emitPm4ReleaseMem`), NVIDIA Ampere/Hopper Pushbuffer + 64-bit GPFIFO (`packNvMethodHdr`/`unpackNvMethodHdr`, `packNvGpfifoEntry`/`unpackNvGpfifoEntry`, `emitNvComputeQmdLaunch`), and VirtIO-GPU 3D/Venus (`encodeVirtioCtrlHdr`/`decodeVirtioCtrlHdr`, `encodeVirtioSubmit3dHdr`/`decodeVirtioSubmit3dHdr`) |
| `IxOS.Gpu` | Reusable zero-`NatLib` pure-Ix GPU client library (`GpuReq`/`GpuResp` pinned to real α-invariant 256-bit Ix 0.6.0 B2M16 hashes `gpuReqTypeHash`/`gpuRespTypeHash`, including `copyBuf`/`fillBuf` and Stage 3 `dmaOpen`/`dmaUpload`/`dmaDownload`/`setWorkers`, explicit `GpuCap`, LE `u32` vector & multi-chunk I/O codecs `splitU32Chunks`/`decodeU32Chunks`/`GpuReadAccum` with proved `decodeU32LeList_encodeU32LeList` & `decodeU32Chunks_splitU32Chunks`, `rfl`-proved `"IXGP"` v1/v2 bytecode builders `vecAddBytecode`/`saxpyBytecode`/`babyBearAddBytecode`/`babyBearMontMulBytecode`/`babyBearNttButterflyBytecode`/`reduceSumBytecode`/`matMulBytecode`/`badRoWriteBytecode`, and `runGpuActor` supporting root and attenuated sub-context channels paired with `gpu_bulk_dma_sip.c` and 4-core parallel SIMT `gpu_simt_worker_main`) |
| `IxOS.Util.*` | 31 100% pure-Ix zero-`NatLib` capability shell coreutils (`Print`, `Nl`, `Head`, `Tail`, `Lines`, `Grepn`, `Grepv`, `Lower`, `Replace`, `Cut`, `Uniq`, `Cksum`, `Tree`, `Append`, `Concat`, `Echo`, `Touch`, `Cp`, `Hexdump`, `Mkdirp`, `Du`, `Count`, `Rmr`, `Cmp`, `Diff`, `Find`, `Rg`, `Dellines`, `Tr`, `Sort`, `Bytes`) sharing verified `IxOS.Util.Common` helpers (`bytesEq_iff`, `u64AddChecked63_spec`, `parseU64Bound63_lt`, `validRelPathBytes_strOfBytes_exact`) and compiled via `ixcc --ixos --replay-only` |
| `IxOS.Stream` | Monitor-typed zero-copy streams & concurrent multi-core pipelines (`StreamMsg` pinned to real α-invariant 256-bit Ix 0.6.0 B2M16 hash `streamMsgTypeHash`, `StreamIn`/`StreamOut`, tail-recursive O(1)-stack `asciiUpperBytes` and streaming line-grep `grepStepChunk`/`grepAll`, overflow-checked `parsePortDecStr` (`parsePortDecStr_rejects_overflow_and_bounds`), reusable pure-Ix drivers `runStreamMap`, zero-copy `PF_R` `runStreamPass`, `runStreamStatsSink`, `runFsSource`/`runFsSourceDyn`, `runFsSink`/`runFsSinkDyn`, `runStreamGrepDyn`, zero-copy `PF_R` 1→2 fan-out `runStreamTee`, and TCP stream bridges `runNetTcpSource`/`runNetTcpSink`) |
| `IxOS.Shell` | 100% pure-Ix capability-native Shell (`runShellActor`) and Catalog/Store (`runCatalogActor`, 51 seeded entries) actors compiled natively via `ixcc --ixos` with zero C: supports interactive & scripted sessions, `caps`/`where`/`lock`, FS verbs, zero-copy `PF_R` `analyze`, streamed > 64 KiB Store loading (`readStoreChunk` + `loadCodeChunks` up to 2 MiB), `run [--ro\|--rw\|--mock]` across all 31 pure-Ix coreutils, concurrent `pipe` pipelines (including dynamic `PF_R` `StreamConfig` stages, zero-copy `tee` fan-out, and TCP `ix-tcp-src`/`ix-tcp-sink` stages), and optional `NetCap` commands (`net-caps`, `http-get`, `dns` reusing held `NetCap`, `fetch-run` with streaming `StreamB3` BLAKE3 verification; proved `isStreamCapKind_classifies_fs_and_net_caps`, `shellMsgPack_net_indices_aligned`, `shell_dns_reuses_held_netcap`, `streamB3Feed_append`) |
| `IxOS.RtM` | Primitive kernel-pure runtime-interaction monad (`RtOp`, `RtRes`, `RtM`, `Monad`, `LawfulMonad`, productive `loop`, static `UsesOnly` confinement + `head_usesOnly`), plus universe-0 `IxCC`-compilable `RtStepMachine` / `RtPureStep` (`simulates_next`, `toStepMachine_eq_next`) and packed numeric `StepReq` ABI (`decode_encode`, `encode_lt`) |
| `IxOS.Memory` | Unified OS slab pool (`allocPrivateSlab`, `setSlabUsedCells`, `releasePrivateSlab`, `transferPrivateSlab`, `freezeSlabToArena`, `addArenaRef`, `releaseArenaRef`, `moveArenaRef`, `detachForChannel`, `attachFromChannel`, `pinSlabForNet`/`unpinSlabFromNet`/`reclaimNetDma`, `pinSlabForGpu`/`unpinSlabFromGpu`/`reclaimAllGpuDma`, `reclaimChannel`, `reclaimSip`) |
| `IxOS.Ipc` | Content-addressed typed channels (`Channel`, `ChannelTable`, `openChannel`, `enqueue`, `dequeue`, `transferSender`, `transferReceiver`, `closeChannel`, `closeSipChannels`, `halfCloseSipChannels`) |
| `IxOS.Scheduler` | Cooperative M:N round-robin fuel scheduler (`SipState`, `SipRecord` with `account`/`entryAddr`, `spawnInAccount`, `CoreExclusive`) |
| `IxOS.Monitor` | Complete pure-Ix monitor state machine `MonitorState.step` (including capability-enforced `admitCodeBy`, `lookupEntryBy`, `spawnEntryWithCaps`, `killSipBy`, `killAccountBy`, `dropCaps`, `queryMonitorStats`, Function Registry `lookupEntry`, typed `spawnEntry` with channel endpoint delegation, clean-exit half-close `exitAndReclaim`, `createAccount`, `killAccount`, `grantFsMount`, `grantNetDriver`/`pinSlabForNet`/`unpinSlabFromNet`, `grantGpuDevice`/`pinSlabForGpu`/`unpinSlabFromGpu`, `openChanToPeer`, `recvAny`) + `MonitorState.WellFormed` |
| `IxOS.Proof` | Machine-checked monitor theorems (standard axioms only): `step_preserves_wellFormed`, `steps_preserves_wellFormed`, `step_conserves_slabs`, `transferSender_wellTyped`, `transferReceiver_wellTyped`, `halfCloseSipChannels_wellTyped`, `sendOwned_transfers_exclusive_write`, `sendFrozen_preserves_readonly`, `ipc_type_soundness`, `cross_sip_slab_reuse`, `account_slab_quota_enforced`, `grantFsMount_unique`, `fsMount_revoked_on_exit`, `fsMount_revoked_on_kill`, `grantNetDriver_unique`, `netDriver_revoked_on_exit`, `netDriver_revoked_on_kill`, `pinSlabForNet_non_holder_refused`, `unpinSlabFromNet_non_holder_refused`, `pinSlabForNet_revokes_cpu_write`, `unpinSlabFromNet_restores_owner`, `grantGpuDevice_unique`, `gpuDevice_revoked_on_exit`, `gpuDevice_revoked_on_kill`, `pinSlabForGpu_non_holder_refused`, `unpinSlabFromGpu_non_holder_refused`, `gpuDma_not_cpu_writable`, `killSip_no_dma_uaf`, `unpinSlabFromGpu_reclaims_dead_owner`, `gpuHolder_exit_reclaims_all_dma`, `killSip_reclaims_all`, `unadmitted_code_refused`, `spawnEntry_unloaded_rejected`, `init_mkUniform_wellFormed` |
| `IxOS.CapProof` | Machine-checked zero-ambient-authority capability & confinement theorems directly on `MonitorState.step` (standard axioms only): `no_cap_lookup_refused`, `no_cap_load_refused`, `no_cap_spawn_refused`, `no_cap_spawnEntry_refused`, `spawn_amplification_refused`, `spawn_non_amplification`, `spawnEntry_child_zero_caps`, `no_cap_kill_refused`, `no_cap_killAccount_refused`, `no_cap_monitorView_refused`, `dropCaps_revokes_and_monotonic`, `confined_sip_zero_control_plane`, `non_holder_no_net_dma_ops`, `non_holder_no_gpu_dma_ops`, `sipCap_toMask_ofMask`, `exitSip_revokes_caps`, `killSip_revokes_caps` |
| `IxOS.FormatProof` | Machine-checked `.ixsip` loader theorems (standard axioms only): `decodeImage_encodeImage`, `validateImage_pure_no_effect_stubs`, `patchImageText_preserves_length`, `patchImageText_only_writes_disp_slots`, `admitImage_prod_rejects_devUnsigned`, `admitImage_rejects_wrong_vkHash`, `admitImage_cache_hit_skips_verifier`, `admitImage_stark_caches_for_reuse` |
| `IxOS.RtMBridge` | Direct `RtM` → `MonitorState.step` execution bridge (`stepRtM`) + `stepRtM_preserves_wellFormed_and_slabs` |
| `IxOS.NativeMonitor` | Closure-free, O(1)-stack `IxCC`-compilable wrapper over `IxOS.Monitor` + `IxOS.Format` with 7 proved fast-path equalities (`takeBytesFast_eq`, `decodeImageFast_eq`, `canonicalImageBytesFast_eq`, `validateImageFast_eq`, `admitImageFast_eq`, `admitImageFastConst_eq`, `patchImageTextFast_eq`) powering zero-libc `ixosd-native` |
| `IxOS.ElfPack` | Pure-Ix zero-`NatLib` ELF64 `ET_REL` `.o` → `.ixsip` packager (`packElfObject`, `packElfList`, `encodeImageFast`, `validateImageFast`): canonicalizes `ixos_*` calls to `E8 00 00 00 00` + sorted `StubReloc`s, resolves internal `.text`/`.rodata` PC32 relocs with page-aligned `.rodata`, rejects forbidden symbols, validates via `validateImage` |
| `IxOS.StandaloneElf` | Pure-Ix zero-`NatLib` static Linux x86-64 ELF64 writer (`emitStandaloneElf`) reusing verified `patchImageText` so any `.ixsip` can also run directly on Linux |
| `IxOS.NativeCompile` / `ixos-compile-native` | Self-hosted 100% static zero-libc `.o → .ixsip` / `.ixsip → ELF64` compiler CLI (`IxOS/scripts/build_native_ixos_compile.sh`, `IxOS/tender/native_compile_cli.c`), compiled directly via `ixcc` (`0` undefined symbols, bit-for-bit identical to host `ixos-compile`) |
| `IxOS.ElfPackSip` | 100% pure-Ix live in-OS `.o → .ixsip` Packer SIP (`runElfPackActor`): reads `.o` chunks over `DirCap`, packs via `IxOS.ElfPack.packElfList` inside its multi-slab heap, writes `.ixsip` back over `DirCap`, streams it into the live Monitor via `stageCodeChunk`, and spawns the freshly packed SIP live |
| `IxOS.PreIxon` / `IxOS.PreIxonProof` | Pure-`Init`, compact, readable, syntax-agnostic, content-addressed pre-elaboration IR (`.ixp`, magic `"IXPR"` v1): 12-constructor `PreExpr` + extensible `PreExpr.form` (zero hardcoded macros/tactics), 4-constructor `PreDecl`, de Bruijn locals with α-invariant `IxOS.Blake3` content hashing, canonical binary codec, readable S-expr printer/parser, and proved α-invariance & binary codec roundtrip theorems |
| `IxOS.IxStoreCore` / `IxOS.IxStoreProof` / `IxOS.IxStore` | 100% pure-Ix, zero-`NatLib`, Jujutsu (`jj`)-like semantic version control SIP over `IxOS.PreIxon` running inside `ixFS` (`runIxStoreActor` + 9-stage `runIxStoreDemoClientActor`): α-invariant BLAKE3-256 content-addressed `PreDecl` storage, sorted `SemTree` with first-class per-definition `TreeValue.conflict`, true LCA 3-way semantic tree merge, stable `changeId` + `predecessors` with automatic topological descendant rebasing, reverse-dependency queries + cascading semantic rename (`cascadeRename`), append-only Operation Log with instant `undo`, zero-copy typed IPC (`IxStoreReq`/`IxStoreResp` pinned in `IxOS.Abi`) + bounded `PF_R` frozen-slab cache, natural `ixFS` persistence (`decls/*.ixp`, `commits/*.ixc`, `bookmarks/`, `workspaces/`, `views/*.ixp`), and 9 machine-checked theorems (`hashPreDeclFast_*_alpha`, `mergeTreeValue_*`, `amendCommitTree_*`, `undoOp_restores_prev_state`, `decU64Leb_encU64Leb_small`, standard axioms only) |
| `IxOS.SelfHost.*` / `ixcc-native` | Self-hosted 100% static zero-libc 32-stage `Ixon → x86-64 ELF64 / .ixsip` compiler backend (`IxOS/scripts/build_native_ixcc.sh`, `IxOS/tender/native_ixcc_cli.c`), verified to a 100% bit-for-bit Stage 2 == Stage 3 self-hosting bootstrap fixed point (`--bootstrap`) with zero Lean runtime and zero libc |
| `IxOS.DevCompiler.*` / `ixcc-dev` | Fast development compiler (`Abi`, `X86Emit`, `IxonDecode`, `UnitCompile`, `Proof`) with **per-Ixon-definition separate compilation** and two-level content caching (`L1` `(addr, prof, flags)` → `L2` body-independent `templateHash` over AST-canonicalized ref indices + `CalleeSig`s, proved in `IxOS.DevCompiler.Proof`). Compiles each reachable constant in parallel via pure-Ix `devCompileUnitRun` into relocatable `.ixobj` (`"IXDO"\x01`), links in `< 1 ms` with D20 binary-search closure dispatch and a 19 KiB zero-libc uniform runtime (`ixdev_rt.c`), and emits `.o`, `.ixsip` (`--ixos` fuel + slab), or static seccomp `--exe [--stdin]` (`140 MB` `dev_unit.ixe` compiles in **91 ms cold / 33 ms warm** vs. `190,674 ms` in `ixcc-native --no-opt`) |
| `IxOS.SelfHost.StageLeanToPreIxon` / `StagePreIxonElab` / `lean-frontend-native` | Self-hosted 100% static zero-libc 3-stage `Lean → PreIxon (.ixp) → Ixon (.ixe)` frontend (`IxOS/scripts/build_native_lean_frontend.sh`, `IxOS/tender/native_lean_frontend_cli.c`), supporting full Lean compilation, `--emit-pre` (`.ixp`), `--show-pre` (readable S-expr), and syntax-agnostic `--from-pre` / `--from-pre-sexpr` elaboration directly into role-bound `0xE5` `.ixe` |
| `ixos-compile` (`IxOSCompile.Main`) | Host CLI: `pack <in.o> -o <out.ixsip> [--entry ...] [--param <word\|frozen\|owned\|chan-send\|chan-recv>:<hex64>] [--ret <hex64>] [--sign-recheck <ed25519SeedHex64>] [--stark-proof <vkHex64> <claimFile> <proofFile>] [--standalone-elf <out.elf>]`, `keygen <ed25519SeedHex64>`, `elf <in.ixsip> -o <out.elf>`, `inspect <in.ixsip>` |
| `ixosd` (`IxOSDaemon.Main` + `IxOS/tender/`) | Multi-core living runtime daemon (`--cores N`, defaulting to host CPU count; `--slabs N`, `--fuel-quantum N`, `--socket PATH`, `--store-dir PATH`, `--mount PATH [--mount-ro]`, `--net-loopback \| --net-allow-all`, `--net-port-range MIN:MAX`, `--gpu-dev <path\|auto\|sw>`, `--pinned-vk HEX64`, `--stark-verifier PATH`, `--dev-allow-unsigned`), executing verified `MonitorState.step` + `AdmissionVerify` on the Monitor thread while $K$ CPU-pinned worker pthreads save/restore full GPR + XMM (`xmm0..xmm15`) context, enforce `IXOS_IO_GPU_{MMAP,MUNMAP}_BO` & the vendor-gated DRM ioctl allowlist (`IxOS/tender/ixos_gpu_hw.h`), and run native `.pure`, `.monadic`, `.monadicStep`, and persistent-heap `.actor` `.ixsip` code |
| `ixosctl` (`IxOSCtl.Main`) | Control-plane CLI over `ixosd`'s Unix socket: `ping`, `account`, `load`, `lookup`, `spawn`, `spawn-pair`, `spawn-bidir`, `spawn-fs`, `spawn-fs-bidir`, `spawn-net`, `spawn-net-bidir`, `spawn-gpu`, `spawn-gpu-bidir`, `open-chan`, `ps`, `memstat`, `kill`, `kill-account`, `shutdown` |
| `IxOS/demos/` | Live Stage 1/2/3 native x86-64 SIP demos: standalone ELF64 + zero-copy IPC + typed `ixos_spawn_typed` / dynamic `ixos_open_chan` (`run_demos.sh`), **zero-C Ix → `ix` → `ixcc` (grounded) → `.ixsip` → 4-core `ixosd`** (`LeanStepApps.lean`, `LeanIpcApps.lean`, `run_lean_ixcc_demo.sh`), **real zero-copy Ix-to-Ix typed heap object sharing + Perceus FBIP in-place mutation across separately compiled `EntryKind.pure` SIPs** via `ixos_call_typed` / `IXOS_SELF_SIP` (`ExprProducer.lean`, `ExprConsumer.lean`, `BadConsumer.lean`, `run_lean_typed_obj_demo.sh`), **100% zero-C persistent-heap pure-Ix typed actors + FBIP** (`AstCacheService.lean`, `TypedOrchestrator.lean`, `run_lean_actors_demo.sh`), **100% zero-C compiler-inserted op-weighted fuel/yield preemption & runaway kill** via `ixcc --ixos-fuel` (`PreemptDemo.lean`, `run_lean_preempt_demo.sh`), **100% zero-C multi-slab dynamic heap growth (> 288 KiB live), live actor boundary compaction & cross-SIP physical slab reuse** via `ixcc --ixos` (`MultiSlabDemo.lean`, `run_lean_multislab_demo.sh`), **100% pure-Ix host-mount Linux FS SIP, zero-syscall writable MemFS, MockFS overlay swap & §2.7 BLAKE3 `StoreCap`** (`IxFsServerApps.lean`, `run_linux_fs_demo.sh`, `run_pure_sip_fs_demo.sh`), **Stage 1/2A/2B/2C/2D networking, pure-Ix DNS/Crypto/VirtNet service SIPs, Ed25519 production admission & Shell networking** (`linux_net_sip.c`, `IxNetApps.lean`, `IxDnsServiceApp.lean`, `IxCryptoServiceApp.lean`, `IxVirtNetApp.lean`, `run_linux_net_demo.sh`, `run_net_stage2_demo.sh`, `run_ixos_net_pure_demo.sh`, `run_net_stage2cd_demo.sh`, `run_ixos_shell_net_demo.sh`), **vendor-agnostic GPU driver SIP, pure-Ix compute, Stage 2 BabyBear 16-pt NTT/INTT, 8 KiB multi-chunk streaming, `fillBuf`/`copyBuf`, `--gpu-dev auto`, and Stage 3 64 KiB zero-copy `OWNED` slab bulk DMA, 4-core parallel SIMT sharding, pure-Ix `IxGpuIR` v2 LDS tree reduction, 4×4 MatMul, BabyBear Poseidon2 4-leaf Merkle tree commitment & AMDGCN `gfx90a` ISA check** (`run_gpu_demo.sh`, `run_gpu_stage2_demo.sh`, `run_gpu_stage3_demo.sh`), **100% pure-Ix Capability Shell, Catalog/Store, 31 pure-Ix coreutils & typed zero-copy stream pipelines (`IxOS.Shell`, `IxOS.Stream`, `IxOS.Util.*`, `pipe`, `tee`, dynamic `StreamConfig`, > 64 KiB streamed Store loading)** (`IxShellApps.lean`, `IxFsApps.lean`, `IxStreamApps.lean`, `IxUtilApps.lean`, `run_ixos_shell_demo.sh [--interactive]`, `run_ixos_utils_demo.sh`, `run_ixos_coreutils_demo.sh`), **self-hosted zero-libc `ixosd-native` (18 suites)** (`run_native_monitor_demo.sh`), **self-hosted 32-stage `ixcc-native` + `ixos-compile-native` + in-OS Packer SIP** (`run_selfhost_backend_demo.sh`), **pure-Ix Steward capability isolation** (`IxStewardApps.lean`, `run_cap_steward_demo.sh`), **100% pure-Ix JJ-like `PreIxon` `IxStore` semantic VCS SIP inside `ixFS`** (`IxStoreApps.lean`, `run_ix_store_demo.sh`), and legacy catalog shell demo (`run_shell_demo.sh [--interactive]`) |
| `IxOSTests.Main` | 585 `#guard_msgs in #print axioms` standard-axiom fences (covering all monitor, capability, format, FS/ObjectStore, networking, Stage 2C pure-Ix service, Stage 2D crypto/handshake/admission, GPU IR/Poseidon2/queue/codegen, and security hardening theorems), concrete upper-half non-vacuity witness (`demoInit_wellFormed`), and full executable test suite (`runAll`, `runFsTests`, `runNetTests`, `runStage2cdTests`, `runGpuTests`, `runGpuStage2Tests`, `runGpuStage3Tests`, and all 31 `IxOSTests.Util.*Test.runTests`) |

## 5. Build, Test & Run Live Demos

```sh
# Build all IxOS libraries, proofs, compiler, daemon, and CLI (zero warnings)
nix develop --command lake -d IxOS build --wfail IxOS IxOSTests ixos-tests ixos-compile ixosd ixosctl

# Run the formal & executable monitor test suite (585 axiom fences + all runtime & coreutils suites)
nix develop --command lake -d IxOS exe ixos-tests

# Run the end-to-end live Stage 1 demo suite:
#   - compiles hello_sip.c -> hello.ixsip + standalone zero-libc static Linux hello.elf and runs it
#   - verifies fail-closed packager rejection of libc calls & production rejection of unsigned .ixsip
#   - runs a 4-core ixosd daemon executing zero-copy FROZEN (PF_R) + OWNED (!) IPC,
#     6 concurrent cooperative spinners across 4 cores, typed `ixos_spawn_typed` (positive +
#     wrong-type & wrong-arity rejections) + dynamic `ixos_open_chan`, and isolated forcible kill
nix develop --command bash IxOS/demos/run_demos.sh

# Run the ZERO-C Ix -> ix -> ixcc (grounded) -> .ixsip -> 4-core ixosd demo:
#   - compiles FIVE pure-Ix roots (`LeanStepApps.{fibStep,echoStep}`,
#     `LeanIpcApps.{producerStep,consumerStep,launcherStep}`) directly to x86-64 with grounded
#     IxCC certification (ZERO C compiler), packs to .ixsip, and executes live:
#     arithmetic, bidirectional zero-copy FROZEN + OWNED IPC between pure-Ix SIPs, and
#     dynamic lookup + spawning of sibling Ix SIPs
nix develop --command bash IxOS/demos/run_lean_ixcc_demo.sh

# Run the REAL zero-copy Ix-to-Ix typed heap object sharing + Perceus FBIP demo:
#   - compiles THREE completely separate source modules (`ExprProducer.lean` `ProdMod.Expr`,
#     `ExprConsumer.lean` α-equivalent `ConsMod.Arith`, and adversarial `BadConsumer.lean`
#     `BadMod.BadExpr`) via `ix` -> replay-verified `ixcc` -> `.ixsip` (`EntryKind.pure`)
#   - verifies live α-invariant 256-bit Ix 0.6.0 B2M16 type hash equality (`Expr == Arith != BadExpr`),
#     fail-closed rejection of `BadExpr`, concurrent multi-core `PF_R` (`rc = INT32_MIN`)
#     pattern-matching with zero copies/faults, and unique (`!`) `OWNED` Perceus FBIP in-place
#     mutation (`out_ptr == in_ptr`, `bump_delta == 0B`)
nix develop --command bash IxOS/demos/run_lean_typed_obj_demo.sh

# Run the 100% ZERO-C persistent-heap pure-Ix typed actors + FBIP demo:
#   - compiles FIVE completely separate source modules (`ExprProducer.lean`, `ExprConsumer.lean`,
#     `BadConsumer.lean`, stateful `AstCacheService.lean`, and `TypedOrchestrator.lean`) via
#     `ix` -> replay-verified `ixcc` -> `.ixsip` (`:pure` & `:actor`) with ZERO C anywhere
#   - verifies live persistent-heap caching of `PF_R` AST pointers across IPC calls, direct
#     isolated `.pure` calls via `IXOS_SELF_SIP`, fail-closed adversarial hash rejection,
#     Perceus FBIP in-place mutation (`fbipOk == 1`), and 64/64 slab reclamation
nix develop --command bash IxOS/demos/run_lean_actors_demo.sh

# Run the 100% ZERO-C op-weighted fuel/yield preemption, debt-carry & runaway kill demo:
#   - compiles tight & heavy unrolled pure-Ix loops (`PreemptDemo.lean`, ZERO manual `yield`s!)
#     via `ix` -> replay-verified `ixcc --ixos-fuel` (`IxCC.X86.FuelSafepoint`: static op-weighted
#     DAG cost `subq $cost, -16(%r15); jbe slow`, 5B `imm8` for `1..127` / 8B `imm32` for `>127`)
#   - verifies 1-core fairness (`fastActor` overtakes `heavyActor` on `--cores 1`), immediate
#     mid-loop `ixosctl kill` of a 5-billion-iteration runaway loop with 64/64 slab reclamation,
#     6 concurrent tight loops migrating across 4 cores, and multi-turn signed debt-carry when
#     a heavy unrolled block (`cost > quantum`) overshoots multiple quanta
nix develop --command bash IxOS/demos/run_lean_preempt_demo.sh

# Run the 100% ZERO-C multi-slab heap growth, live boundary compaction & cross-SIP reuse demo:
#   - compiles pure-Ix heap-heavy roots (`MultiSlabDemo.lean`) via `ix` -> replay-verified
#     `ixcc --ixos` (`--ixos-fuel` + `--ixos-slab`: dynamic `ixos_slab_alloc` refills chained
#     at `[r15 - 8]`) -> `ixos-compile pack`
#   - verifies two simultaneously live 5-slab (`288 KiB`, 12,000 live cons cells) `burstActor`s
#     interleaving inside an 8-slab total pool via live heap-state boundary compaction (keeping
#     a slab-5 `UList` alive across relocation and returning 4 physical slabs to the sibling SIP!),
#     4-core multi-slab `:pure` scalar & evacuated-heap calls under preemption, adversarial
#     per-account `slabQuota = 3` OOM rejection (`exited 65`, 64/64 reclaimed), and single-slab
#     contrast without `--ixos-slab`
nix develop --command bash IxOS/demos/run_lean_multislab_demo.sh

# Run the 100% Pure-Ix Host-Mount Linux FS SIP, attenuated DirCap, PF_R page cache & Pure-Ix Overlay-FS demo:
#   - starts 4-core `ixosd --mount <host_dir>` with unique `fsMountHolder` `IoCap` granted to
#     100% pure-Ix `IxFsSrvMod.linuxFsStep` (`ixcc --ixos --replay-only`, ZERO C FS driver!)
#   - exercises mkdir, atomic CoW write, stat, deterministic sorted readdir, read, rename, unlink,
#     nested attenuated `DirCap` minting (`/` -> `alice` RW -> `alice/src` RO via `ixos_open_chan_peer`
#     + `ixos_ipc_recv_any`), and hardware zero-copy `PF_R` page-cache sharing (`worker_ptr == alice_ptr`)
#   - verifies all adversarial controls fail closed (path traversal, symlink escape, RO write/unlink/
#     escalation, rogue direct `ixos_io(IXOS_IO_FS_*)` -> `-EPERM`, duplicate `spawn-fs` -> rejected),
#     and swaps the exact same worker binary onto the 100% pure-Ix `IxFsSrvMod.mockFsStep` SIP!
nix develop --command bash IxOS/demos/run_linux_fs_demo.sh

# Run the 100% Pure-Ix SIP FS Suite (Zero-Syscall Writable MemFS + Pure-Ix LinuxFS + §2.7 BLAKE3 StoreCap):
#   - ZERO C in any FS, ObjectStore, or client SIP (`IxFsServerApps.lean` -> `ixcc --ixos --replay-only`)
#   - Test A: zero-`IoCap` writable `memFsStep` CRUD, sorted `readdir`, shared `PF_R` page-cache pointer
#     across parent & attenuated RO child `DirCap` (`tag=701/702`), and 6/6 adversarial blocks (`tag=703`)
#   - Test B: dynamic `mintSubdir` + `spawnTyped` of `objectStoreStep` over `linuxFsStep` (`--mount`),
#     pure-Ix BLAKE3-256 `IXOB` persistence (`tag=801`), warm `PF_R` pointer match (`tag=802`), schema
#     mismatch refusal `EPROTO=71` (`tag=803`), `evictCache` cold disk re-hash (`tag=804`), LIVE 1-bit
#     disk corruption refusal `EBADMSG=74` (`tag=805`), and 64/64 slabs reclaimed!
nix develop --command bash IxOS/demos/run_pure_sip_fs_demo.sh

# Run the Stage 1 Linux host-network SIP, attenuated NetCap, DMA pin, virtual switch & adversarial demo:
#   - starts 4-core `ixosd --net-loopback` with unique `netHolder` `IoCap` granted to
#     `linux_net_sip.c` (zero libc, zero syscalls, round-robin `ixos_ipc_recv_any` multiplexing)
#   - exercises loopback TCP Echo, HTTP/1.1 (`GET /status` -> `200 OK`), UDP ping/pong,
#     Monitor-enforced TX DMA slab pinning (`IXOS_IO_NET_PIN_SLAB`/`UNPIN_SLAB` -> `SlabOwner.netDma`),
#     and attenuated connect-only single-port `NetCap` delegation (`NetReq.mintCap` via `ixos_open_chan_peer`)
#   - verifies all adversarial controls fail closed (listen/UDP refusal, wrong-port & 8.8.8.8 escape,
#     `mintCap` amplification, cross-client socket hijack, non-root quit, rogue direct `ixos_io` -> `-EPERM`,
#     duplicate `spawn-net` -> rejected) plus clean-exit & `kill` `netHolder` revocation
#   - runs Tests E–G: zero-`IoCap` pure-IPC virtual switch (`virt_net_sip.c`) reusing the exact same
#     client binary with zero Linux sockets, host `--net-port-range 20000:20050` enforcement, and
#     forcible mid-connection client `kill` automatic OS socket reclamation with 64/64 slabs free
nix develop --command bash IxOS/demos/run_linux_net_demo.sh

# Run the Stage 2A + 2B IPv6, Epoll, RX/TX DMA, Rate Quota, Isolated DNS Resolver & RFC 8439 AEAD Remote Admission demo:
#   - Suite 1: IPv6 `::1` TCP & UDP, fail-closed `::ffff:` / `2001:db8::1` / no-IPv6-cap blocks,
#     `IXOS_IO_NET_EPOLL_WAIT`, `IXOS_IO_NET_RX_DMA_RECV`, 10,000B multi-chunk streaming, 64B rate quota
#   - Suite 2: isolated `dns_resolver_sip.c` (attenuated UDP NetCap, `PF_R` TTL cache hit, A + AAAA,
#     fail-closed RFC 1035 compression-loop rejection)
#   - Suite 3: isolated `noise_proxy_sip.c` (RFC 8439 ChaCha20-Poly1305 + BLAKE3 startup self-tests,
#     tamper & monotonic-nonce replay defense, encrypted remote fetch of `hello_remote.ixsip` ->
#     BLAKE3 check -> `ixos_load_code` -> live execution `REMOTE_ADMITTED_SIP_EXECUTED`, 64/64 slabs free)
nix develop --command bash IxOS/demos/run_net_stage2_demo.sh

# Run the Stage 1.5 100% Pure-Ix Network Actors & Real α-Invariant Ix 0.6.0 B2M16 Hash Verification demo:
#   - verifies all 6 real α-invariant 256-bit Ix 0.6.0 B2M16 protocol hashes live
#   - compiles all 7 pure-Ix actors (`IxNetApps.lean`: HTTP/1.1 server & client, UDP echo,
#     `StreamMsg` TCP source/sink bridges, DNS client, Crypto proxy client — ZERO C, ZERO `NatLib`)
#     via `ix` -> `ixcc --ixos --replay-only` -> `ixos-compile pack`
#   - runs live pure-Ix UDP echo & attenuated pure-Ix HTTP/1.1 Server+Client against BOTH
#     `linux_net_sip` and zero-`IoCap` `virt_net_sip` (works identically on `ixosd` and `ixosd-native`)
nix develop --command bash IxOS/demos/run_ixos_net_pure_demo.sh

# Run the Stage 2C/2D 100% Pure-Ix Services, Production Ed25519 Admission & Idle Reaper demo:
#   - compiles all 3 pure-Ix zero-C, zero-`NatLib` Stage 2C service SIPs (`ix_dns_resolver.ixsip`,
#     `ix_crypto_proxy.ixsip`, `ix_virt_net.ixsip`) via `ix` -> `ixcc --ixos --replay-only`
#   - Suite A: pure-Ix isolated DNS Resolver (cold A, `PF_R` TTL cache hit, AAAA, loop rejection)
#   - Suite B: pure-Ix AEAD + BLAKE3 Crypto Proxy (`capBitLoad=2`, encrypted tunnel, tamper/replay
#     & BLAKE3 hash-mismatch rejection, remote `.ixsip` fetch -> admission -> live execution)
#   - Suite C: pure-Ix zero-`IoCap` Virtual Switch serving pure-Ix UDP & HTTP/1.1 clients (ZERO C!)
#   - Suite D: production `--pinned-vk` Ed25519 `.recheckCert` admission (NO `--dev-allow-unsigned`!):
#     rejects unsigned, wrong-key, and tampered `.ixsip`; admits & executes valid signed `.ixsip`
#   - Suite E: active idle-socket timeout reaper (`NET_IDLE_REAP_OK`, self-attenuation, `-EBADF`)
nix develop --command bash IxOS/demos/run_net_stage2cd_demo.sh

# Run the Stage 2C.4 100% Pure-Ix Interactive Shell Networking & TCP Stream Pipelines demo:
#   - boots pure-Ix Shell with `ch0=fsReq, ch1=fsResp, ch2=netReq, ch3=netResp`
#   - exercises `caps`, `net-caps`, `http-get`, `dns` (A + loop rejection), `fetch-run` (incremental
#     BLAKE3-256 mismatch refusal + live remote admission & run), and TCP `pipe` (`ix-cat -> ix-upper
#     -> ix-tcp-sink` and `ix-tcp-src -> ix-grep -> ix-save-to --rw`) with 64/64 slabs free
nix develop --command bash IxOS/demos/run_ixos_shell_net_demo.sh

# Run the Vendor-Agnostic GPU Primitives & 100% Pure-Ix GPU Compute demo:
#   - verifies live α-invariant 256-bit Ix 0.6.0 B2M16 hashes of `IxOS.Gpu.GpuReq`/`GpuResp` match
#     `IxOS/tender/ixos_gpu_abi.h`, compiles `gpu_driver_sip.c` (DRM probing + IXGP validator/SIMT
#     executor + attenuated sub-contexts + scrub-on-free), `gpu_rogue_sip.c` (rogue `-EPERM` +
#     live `pinSlabForGpu`/`unpinSlabFromGpu` hardware `mprotect`), and pure-Ix `IxGpuApps.lean`
#   - executes pure-Ix `vecAdd`, `saxpy`, and BabyBear modular field addition over `PF_R` frozen
#     slabs + 6/6 adversarial kernel/RO/sub-context isolation controls + duplicate `spawn-gpu`
#     rejection with 64/64 slabs free and `gpuDma=0`
nix develop --command bash IxOS/demos/run_gpu_demo.sh

# Run the Stage 2 GPU Compute, BabyBear 16-pt NTT/INTT & Multi-Chunk Streaming demo:
#   - exercises 100% pure-Ix BabyBear Montgomery multiplication & 16-pt Radix-2 NTT/INTT round-trip,
#     8 KiB multi-chunk streaming (`splitU32Chunks`/`GpuReadAccum`), device-side `fillBuf`/`copyBuf`,
#     `--gpu-dev auto` probing with vendor-gated DRM ioctl allowlist & `IXOS_IO_GPU_{MMAP,MUNMAP}_BO`,
#     and AMDGCN `gfx90a` ISA lowering check
nix develop --command bash IxOS/demos/run_gpu_stage2_demo.sh

# Run the Stage 3 64 KiB Zero-Copy Bulk DMA, 4-Core Parallel SIMT & IxGpuIR v2 Compute demo:
#   - exercises 64 KiB zero-copy `OWNED` slab bulk DMA (`dmaOpen`/`dmaUpload`/`dmaDownload`,
#     `gpu_bulk_dma_sip.c`) and 4-core parallel SIMT workgroup sharding (`setWorkers`,
#     `gpu_simt_worker_main`) across 256 workgroups (16,384 `u32` elements)
#   - runs 100% pure-Ix `"IXGP"` v2 compute kernels: LDS tree reduction (`reduceSumKernel`),
#     4×4 MatMul (`matMulKernel`), and width-8 BabyBear Poseidon2 4-leaf Merkle tree commitment
#     (`poseidon2Perm8Kernel`/`poseidon2MerkleLayerKernel`), plus real `gfx90a` AMDGCN
#     `ds_write_b32`/`ds_read_b32`/`s_barrier` LDS/barrier/Poseidon2 ISA lowering checks
nix develop --command bash IxOS/demos/run_gpu_stage3_demo.sh

# Launch the persistent interactive IxOS Capability Shell with all 51 catalog apps cached:
#   - builds & caches all 51 `.ixsip` apps (FS, 10 stream stages, all 31 `ix-coreutils`, compute,
#     and TCP stream stages) once under `IxOS/.lake/build/shell-store/`, then launches `ixosd-native`
#     directly attached to your TTY (<1s cached startup)
#   - options: `--mount <dir>` (default `$HOME/.ixos/home`), `--ro`, `--net-loopback` (default),
#     `--net-allow-all`, `--net-port-range A:B`, `--no-net`, `--cores N`, `--slabs N`, `-c '<cmds>'`,
#     `--rebuild`, `--build-only`
IxOS/scripts/ixos-shell.sh --mount /path/to/dir

# Run the 100% Pure-Ix 31-Coreutil Shell Suites (Wave 1 utilities + Wave 2/3 `ix-coreutils`):
nix develop --command bash IxOS/demos/run_ixos_utils_demo.sh
nix develop --command bash IxOS/demos/run_ixos_coreutils_demo.sh

# Run the Phase 1 100% Pure-Ix Capability-Confined AI Coding Agent SIP (`IxAgent`) E2E demo:
#   - compiles `IxAgentApps.lean` (`IxOS.Json` + `IxOS.AgentEdit` + `IxOS.AgentProto` + `IxOS.Agent`)
#     via `ix-compile` -> `ixcc --ixos --replay-only` with strict zero-`NatLib` `nm -u` check
#   - spawns `IxAgent` with `capMask = 0` (ZERO Monitor caps; ONLY explicit `DirCap` + `NetCap`)
#   - Suite A (`--mount` RW): 4-turn autonomous OpenAI `/v1/chat/completions` loop alternating
#     `Content-Length` & RFC 9112 chunked HTTP/1.1 (`list_dir`, ranged `read_file`, adversarial
#     traversal & ambiguous-edit rejections, `search_file`, surgical `edit_file`, `write_file`)
#   - Suite B (`--mount --mount-ro` RO): verifies `read_file` succeeds while `write_file` &
#     `edit_file` fail closed with `EROFS (30)` leaving disk untouched and 128/128 slabs free
nix develop --command bash IxOS/demos/run_ixos_agent_demo.sh
# Or sit directly at the live interactive `ix-agent>` prompt in your terminal:
nix develop --command bash IxOS/demos/run_ixos_agent_demo.sh --interactive

# Run the 100% Static Zero-Libc Self-Hosted Native IxCC Monitor (`ixosd-native`) E2E suite:
#   - compiles `IxOS.NativeMonitor` (wrapping the exact verified `IxOS.Monitor` + `IxOS.Format`
#     with 7 kernel-replayed O(N), O(1)-stack fast-path equality theorems including
#     `admitImageFastConst_eq`) via `ix compile` -> `ixcc compile --ixos-slab --replay-only` ->
#     `monitor_core.o` (sole extern: `ixos_slab_alloc`)
#   - links `IxOS/.lake/build/bin/ixosd-native` with `-static -nostdlib -no-pie` against
#     freestanding raw-syscall `nolibc/` (`start_x86_64.S`, `nolibc_pthread.c`, `nolibc_libc.c`),
#     `tender.c` (`-DIXOS_NOLIBC -DIXOS_TENDER_NO_LEAN`), `native_daemon.c`, `blake3_mini.c`,
#     `ed25519_mini.c` (production `--pinned-vk` Ed25519 `.recheckCert` admission), and
#     `trampoline.S` (`%fs:16` direct TCB TLS)
#   - runs all 18 self-hosted native monitor suites directly on `ixosd-native` with 64/64 slabs
#     free: the static zero-libc gate (`readelf -l` + `ldd`: zero `INTERP`/`DYNAMIC` segments,
#     ZERO `libc.so.6`, `libpthread`, `ld.so`, `libleanshared`, `mimalloc`, or `libgmp`) plus
#     all 17 live E2E demos (`run_demos`, `run_linux_fs_demo`, `run_lean_actors_demo`,
#     `run_lean_multislab_demo`, `run_lean_preempt_demo`, `run_ixos_shell_demo`,
#     `run_cap_steward_demo`, `run_selfhost_backend_demo`, `run_pure_sip_fs_demo`,
#     `run_linux_net_demo`, `run_net_stage2_demo`, `run_ixos_net_pure_demo`,
#     `run_net_stage2cd_demo`, `run_ixos_shell_net_demo`, `run_gpu_demo`,
#     `run_gpu_stage2_demo`, and `run_gpu_stage3_demo`)!
nix develop --command bash IxOS/scripts/build_native_ixosd.sh
nix develop --command bash IxOS/demos/run_native_monitor_demo.sh

# Build & verify the 100% static zero-libc self-hosted compiler backend (`ixos-compile-native`,
# `ixcc-native` Stage 1 -> Stage 2 -> Stage 3 bit-for-bit fixpoint, and live in-OS Packer SIP):
nix develop --command bash IxOS/scripts/build_native_ixos_compile.sh
nix develop --command bash IxOS/scripts/build_native_ixcc.sh --bootstrap
nix develop --command bash IxOS/demos/run_selfhost_backend_demo.sh

# Build & benchmark the fast per-Ixon-definition content-cached dev compiler (`ixcc-dev`):
#   - 100% static zero-libc binary (`IxOS/.lake/build/bin/ixcc-dev`) compiling each reachable Ixon
#     definition independently in parallel with L1 addr + L2 `templateHash` caching (1-leaf body edit
#     recompiles ONLY 1 definition while all callers hit L2 despite rotated Merkle addresses)
#   - verifies correctness parity vs `ixcc-native --no-opt` (O(1)-stack tail loops, `BigNat`, user
#     inductives/`casesOn`/closures/PAPs, `UInt64`/`Array`/`ByteArray`/`String`, `--exe --stdin`),
#     L1/L2 caching + signature-change ABI invalidation, live `--ixsip --ixos` actor execution on
#     4-core `ixosd-native` (0 leaked slabs), and compilation-speed benchmarks on `dev_unit.ixe`
#     (91 ms cold / 33 ms warm vs 190,674 ms `ixcc-native --no-opt`) & `stage0_ixon.ixe` (99 ms cold / 31 ms warm)
nix develop --command bash IxOS/scripts/build_native_ixcc_dev.sh
nix develop --command bash IxOS/demos/run_ixcc_dev_demo.sh

# Build & verify the 100% static zero-libc self-hosted Lean -> PreIxon -> Ixon frontend (`lean-frontend-native`):
#   - 3 decoupled pure-Ix stages compiled natively by `ixcc-native` with 0 undefined symbols:
#     `StageLeanToPreIxon` (`fe0_`: Lean text -> PreIxon `.ixp` / S-expr),
#     `StagePreIxonElab` (`fe1_`: PreIxon `.ixp` / S-expr -> IxonLite),
#     `StageIxeEmit` (`fe2_`: IxonLite -> role-bound `.ixe` format-5 `0xE5` + `0xE8 0x03` RoleTable)
#   - supports `--emit-pre`, `--show-pre`, `--from-pre`, `--from-pre-sexpr`, and computable
#     `Nat.rec` core arithmetic (`Nat.pred`/`add`/`sub`/`mul`/`pow`/`beq`/`ble`)
#   - `run_lean_frontend_demo.sh` exercises 100% zero-host-Lean compilation (`source.lean` ->
#     `lean-frontend-native` -> `ixcc-native --exe` standalone static ELF, 7 fail-closed negative
#     controls, live `.ixsip` execution on 4-core static zero-libc `ixosd-native` with 0 leaks,
#     bit-for-bit `--from-pre` / `--from-pre-sexpr` equivalence, and pure hand-authored PreIxon S-expr)
nix develop --command bash IxOS/scripts/build_native_lean_frontend.sh
bash IxOS/demos/run_lean_frontend_demo.sh

# Run the 100% Pure-Ix Typed JJ-Like `PreIxon` `IxStore` SIP Inside `ixFS` E2E demo:
#   - verifies exact α-invariant 256-bit Ixon v6 hashes for `IxStoreReq` & `IxStoreResp`
#   - compiles 4 pure-Ix SIPs (`IxStoreApps.lean`: `memFsStep`, `linuxFsStep`, `ixStoreStep`,
#     `ixStoreDemoClientStep` — ZERO C, ZERO `NatLib`) via `ix` -> `ixcc-native --ixos` -> `ixos-compile-native`
#   - runs all 9 semantic VCS assertions live on 4-core static zero-libc `ixosd-native` under BOTH
#     zero-syscall `MemFS` and host-mounted `LinuxFS --mount` (α-dedup, zero-copy `PF_R` `PreDecl`
#     pointer invariance, parallel non-overlapping edits + auto-rebase with stable `changeId`,
#     first-class semantic conflict + resolution, reverse dependencies + cascading rename, JJ
#     Operation Log `undo`, `views/default.ixp` materialization, and 64/64 slabs free)
#   - verifies the natural `ixFS` store tree (`decls/*.ixp`, `commits/*.ixc`, `bookmarks/`,
#     `workspaces/`, `views/default.ixp`) and compiles `views/default.ixp` directly with ZERO host
#     Lean via `lean-frontend-native --from-pre` -> `ixcc-native --exe` -> prints `115`
bash IxOS/demos/run_ix_store_demo.sh

# Run the Zero-Ambient-Authority Capabilities & 100% Pure-Ix Steward SIP demo:
#   - compiles `IxStewardApps.lean` (`IxOS.Steward`: Steward service, confined client, and
#     adversarial `ixRogueCap` actor, ZERO C!) via `ix` -> `ixcc --ixos --replay-only` -> `.ixsip`
#   - verifies client self-attenuation (`dropCaps 31 -> 0`) blocks direct `queryMonitorStats`,
#     delegated Steward telemetry & refusal of capability amplification (`requestedMask = 31`),
#     `5/5` confined rogue-cap attack blocks (`actor-log tag=901 v0=5 v1=0`), selective permanent
#     Steward cap shedding (`31 -> 11`), clean shutdown (`tag=900 v0=1 v1=5`), and 64/64 slabs free
nix develop --command bash IxOS/demos/run_cap_steward_demo.sh

# Run the 100% Pure-Ix Capability Shell + Linux FS + Typed Zero-Copy Streams + `tee` Fan-Out demo:
#   - compiles `IxShellApps.lean` (`IxOS.Shell`: 100% pure-Ix Shell & Catalog/Store SIPs, ZERO C!),
#     `IxFsApps.lean` (`IxOS.Fs`), and `IxStreamApps.lean` (`IxOS.Stream`: 10 pure-Ix pipeline
#     actors packed into a single > 100 KiB `store/ix_streams.ixsip`) via `ix` -> `ixcc --ixos`
#   - exercises `caps`, `apps`, `mkdir`, `enter`, `where`, `write`, `mv`, `rm`, `ls`, `info`,
#     zero-copy `PF_R` `read` + `analyze` (exact `PF_R` page-cache slab to pure-Ix `analyzeResp`),
#     least-privilege `run ix-read` / `run ix-write` (RO `EACCES`), `run ix-write --rw`,
#     `run ix-bigfile --rw` (10,000B 3-chunk I/O), concurrent Monitor-typed `pipe` pipelines over
#     `Chan IxOS.Stream.StreamMsg` (streamed > 64 KiB `ix_streams.ixsip` via pure-Ix Catalog +
#     `loadCodeChunks`, zero-copy `PF_R` `ix-pass`, dynamic `PF_R` `StreamConfig` stages
#     `ix-cat <file>`, chunk-invariant `ix-grep <pat>`, `ix-save-to <file>`, and zero-copy `PF_R`
#     1->2 fan-out `tee (ix-wc, ix-save-to tee_out.txt)`), `run ix-read --mock`, `ix-fib`,
#     session `lock`, and zero-C `ixPipelineStep`!
nix develop --command bash IxOS/demos/run_ixos_shell_demo.sh
# Or sit directly at the live interactive `ixos [/:rw]>` prompt in your terminal:
nix develop --command bash IxOS/demos/run_ixos_shell_demo.sh --interactive

# Run the original Shell SIP + Catalog/Store SIP name-search, dynamic load, and spawning demo:
#   - Shell SIP talks to an unprivileged Catalog/Store SIP over zero-copy IPC
#   - searches by name, tag, summary, unique prefix, or raw 64-hex hash; checks live Monitor
#     Function Registry status via `ixos_lookup_entry`; on a miss for `leanfib`, fetches
#     grounded `ixcc`-compiled `lean_fib.ixsip` from `--store-dir` over zero-copy IPC, dynamically
#     admits it via `ixos_load_code`, and spawns it immediately via `ixos_spawn`
nix develop --command bash IxOS/demos/run_shell_demo.sh
# Or sit directly at the live interactive `ixos>` prompt in your terminal:
nix develop --command bash IxOS/demos/run_shell_demo.sh --interactive
```

### Manual Usage

```sh
# 1. Compile & Ed25519-sign a freestanding x86-64 `.o` into `.ixsip` (+ optional static Linux ELF64)
SEED=9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60
VK=$(IxOS/.lake/build/bin/ixos-compile keygen "$SEED")
cc -c -O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
   -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
   -I IxOS/tender IxOS/demos/hello_sip.c -o /tmp/hello.o
IxOS/.lake/build/bin/ixos-compile pack /tmp/hello.o -o /tmp/hello.ixsip \
   --entry hello_main=1111111111111111111111111111111111111111111111111111111111111111:monadic \
   --sign-recheck "$SEED" \
   --standalone-elf /tmp/hello.elf
/tmp/hello.elf

# 2. Start the living multi-core runtime daemon with pinned production Ed25519 admission
IxOS/.lake/build/bin/ixosd --cores 4 --slabs 64 --socket /tmp/ixosd.sock --pinned-vk "$VK" &

# 3. Load and run `.ixsip` programs via `ixosctl`
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock account 1000 32 100
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock load /tmp/hello.ixsip
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock spawn 0 1111111111111111111111111111111111111111111111111111111111111111
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock ps
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock memstat
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock shutdown
```
