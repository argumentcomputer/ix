# IxOS — A Living Runtime Operating System for Ix

`IxOS` is a pure-Lean, formally verified operating-system runtime core built around
the thesis that **a language runtime is already a mini-OS**—and by turning it into a
**single long-lived host process** that manages memory slabs, cooperative M:N
scheduling, admission, and zero-copy typed IPC for *all* running Ix programs, it can
progressively **eat Linux from the inside out** until only a thin bare-metal Ring-0
tender remains.

This package (`«ix-os»`) has **zero external dependencies** (pure `Init`, Lean `4.34.1`,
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
│  │          IxOS Monitor Core (Pure Lean, compiled by IxCC)         │  │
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
     words, <25% up to 2,048 words). Pure Lean values are acyclic, so no cycle collector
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
       Compiled pure-Lean SIPs are not capped at a single 64 KiB slab: `IxCC.X86.FuelSafepoint`
       rewrites verified idempotent bump-allocation OOM edges to a cold `ixos_slab_alloc`
       refill stub (`StubId.slabAlloc = 1`) that links fresh 64 KiB slabs onto an intrusive
       chain headed at `[r15 - 8]` (`IxCC.Rt.reservedOffs`), updates `bump`/`limit`, and
       retries in place (while enforcing per-account `Account.slabQuota` fail-closed via
       `MonitorState.step (.allocSlab ...)`). Because pure Lean state at an actor step boundary
       is a self-describing, acyclic DAG, `ixosd` compacts live actor state back into slab 0
       (preserving held `PF_R` frozen pointers zero-copy) and releases every dead extra slab
       via `ixos_slab_free` back to the global pool while the actor is still alive—defeating
       cross-SIP fragmentation with zero tracing GC, zero stack maps, and zero write barriers.

3. **Content-Addressed Zero-Copy Typed IPC (`Chan a_T`)**
   - Every Lean inductive type has an $\alpha$-invariant 256-bit BLAKE3 address `a_T`
     in Ixon v5. Channels are typed by `typeAddr : Digest` (`IxOS.Ipc`).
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
    between yields, enabling trivial single-root boundary compaction and pure-Lean zero-copy
    IPC / lookup / dynamic spawn via `StepReq` kinds `0..7`: `arg`, `write`, `writeErr`,
    `exit`, `read`, `yield`, `rtOp`, `bufPut`).
  - `.actor`: persistent-heap pure-Lean stateful service (`cx_init` runs once at SIP startup
    so live Lean algebraic data structures and held `PF_R` frozen pointers persist across
    IPC messages and direct isolated `.pure` calls via `ixos_call_typed` / `IXOS_SELF_SIP`).
    Held `FROZEN` arenas and exclusive `OWNED` slabs forward zero-copy, while newly
    constructed Lean return values evacuate into fresh isolated slabs at the boundary.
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
| `1` | `.recheckCert` | Local / trusted-source builds via native `IxCC.CompileClaim` / `Ring0Sip` check | Yes, keyed by `(codeHash, pinnedVkHash, isa, policy)` |
| `2` | `.starkProof` | Untrusted remote binaries via pinned EP1 STARK verifier (`vkHash == pinnedVkHash`) | Yes, keyed by `(codeHash, pinnedVkHash, isa, policy)` |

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

- **Part A — Verified Monitor Core (Pure Lean, `IxOS/`):** `MonitorState.step`, `MemPool`,
  `ChannelTable`, `SchedState`, and `Format` (`decodeImage` / `patchImageText` / `admitImage`).
  - *Stage 1 (implemented in `IxOSDaemon/`):* compiled directly by Lean and executed on a
    single-owner Monitor reactor thread (`IxOSDaemon.Main`) — `ixosd` runs the exact proved
    Lean monitor from day one with zero unverified shadow state machine.
  - *Stage 2:* compiled directly by `IxCC` (zero Lean runtime, zero libc).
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
  `FsResp`, pinned by their real α-invariant 256-bit Ixon v5 hashes in `IxOS.Fs`, `IxOS.Abi`,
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

---

## 3. Staged Roadmap ("Eating Linux From the Inside Out")

| Stage | Deliverable | Status |
| --- | --- | --- |
| **Stage 0** | Pure-Lean `IxOS` monitor state machine (`Types`, `Memory`, `Ipc`, `Scheduler`, `Monitor`), `.ixsip` wire codec / `rel32` patcher / admission cache (`Format`), `RtM` monad, and machine-checked proofs (`Proof`, `FormatProof`, `RtMBridge`) | **Implemented** (`IxOS/IxOS/`) |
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
| `IxOS.Fs` | Reusable pure-Ix capability filesystem client library (`FsReq`/`FsResp` pinned to real α-invariant 256-bit Ixon v5 hashes `fsReqTypeHash`/`fsRespTypeHash`, explicit `DirCap` handle, `TextStats` with proved chunk-boundary invariance `updateList_append` and lossless bit-packing `unpack_pack`, multi-chunk `splitChunks`/`repeatBytes`, and reusable `runFsActor` driver supporting single-RPC, atomic/multi-chunk `writeAll`, multi-chunk `PF_R` streaming `readStatsAll`, and zero-copy `callPure`) |
| `IxOS.Abi` | Shared cross-SIP pure-Ix wire types & pinned real α-invariant 256-bit Ixon v5 hashes: immediate-safe `Hash256` (`8 × 32-bit` lanes, zero big-Nat in `IxCC`), `StreamConfig` (`file \| pattern \| pair`), `DynSpawnArg`, native `CatalogReq`/`CatalogResp`/`CatalogEntry`, capability masks + `StewardReq`/`StewardResp`, and §2.7 `StoreReq`/`StoreResp` (`errCorrupt`, `errTypeMismatch`) |
| `IxOS.FsAbi` | Extended `ixos_actor_entry` event (`evTag 0..7`) & step (`tag 0..38`, adding `recvAnyChan`, `openChanPeer`, `freezeVal`, host-FS `fsMountHolder` I/O ops, and `getChanId`) ABI plus shared zero-`NatLib` byte/string/hex utilities |
| `IxOS.Blake3` | 100% pure-Ix, `Init`-only, zero-`NatLib` single- & multi-chunk BLAKE3-256 (`blake3Bytes`, `blake3ByteArray`, `blake3Digest`) using 32-bit masked `UInt64` lanes with kernel-proved official vectors (`""`, `"abc"`, 64B, 65B, 1024B, 1025B, 2049B) and 32-bit lane bounds (`blake3Bytes_lanes_lt_2p32`) |
| `IxOS.FsCore` | Verified zero-`NatLib` pure-Ix filesystem core shared by all pure-Ix FS SIPs: strict path validation & prefix confinement (`isValidRelBytes`, `resolveUnderPrefix`), 32-slot `MountCap` table with monotonic RO/RW attenuation (`mintAttenuatedCap`), bounded 16-entry `PF_R` `PageCacheEntry` cache (`lookupCache`, `insertCache`, `invalidatePath`), and full writable in-memory capability VFS (`MemFsTree`, sorted `memReaddir`, `memFsDispatch`) |
| `IxOS.FsServer` | 100% pure-Ix FS server actors compiled via `ixcc --ixos --replay-only` (ZERO C, ZERO `NatLib`): `runLinuxFsActor` (drop-in host-mount `--mount` driver SIP replacing `linux_fs_sip.c` with hardware `PF_R` page cache), `runMockFsActor` (replacing `mock_fs_main`), and `runMemFsActor` (full writable zero-syscall VFS SIP with `DirCap` attenuation and `PF_R` page cache) |
| `IxOS.FsProof` | 36 machine-checked theorems directly on executed `IxOS.FsCore` functions (standard axioms only): `isValidRelBytes_no_dotdot`, `resolveUnderPrefixBytes_prefix_confined`, `resolveUnderPrefix_rejects_traversal`, `mintAttenuatedCap_monotonic_ro`, `mintAttenuatedCap_never_root`, `invalidatePath_clears_all`, `insertCache_bounded`, `lookupCache_after_insert`, `memFsDispatch_ro_preserves_tree`, `memFs_write_atomic_read_roundtrip`, `sortDirEntries_sorted` |
| `IxOS.ObjectStoreCodec` | Zero-`NatLib` pointer-free canonical `IXOB` v1 wire codec (`encodeEnvelopeBytes`, non-wrapping `listHasLenU64`-guarded `decodeEnvelopeBytes`), `blobFileName`, `verifyEnvelopeWith`, bounded warm `PF_R` `StoreCacheEntry` cache, and 26 machine-checked codec/cache theorems (`decodeEnvelopeBytes_encodeEnvelopeBytes`, `decodeEnvelopeBytes_payload_le`) |
| `IxOS.ObjectStore` | 100% pure-Ix §2.7 BLAKE3 `StoreCap` & typed-object `PF_R` persistence SIP (`verifyEnvelope`, `runObjectStoreActor`) plus pure-Ix zero-C E2E clients (`runStoreDemoClientActor`, `runMemFsDemoClientActor`) |
| `IxOS.ObjectStoreProof` | Machine-checked §2.7 BLAKE3 `StoreCap` & confinement theorems (standard axioms only): `verifyEnvelope_blake3_accepts_honest`, `verifyEnvelope_blake3_rejects_bitflip`, `verifyEnvelope_blake3_rejects_type_mismatch`, unconditional `verifyEnvelope_blake3_ok_implies_authentic`, `blobFileNameBytes_isValidRel`, and kernel-checked bit-flip & schema-mismatch non-vacuity witnesses (`witness_bitflip_rejected`) |
| `IxOS.Steward` | 100% pure-Ix zero-ambient-authority **Steward SIP** (`runStewardActor`), confined client (`runStewardClientActor`), and adversarial rogue-capability actor (`runRogueCapActor`) compiled via `ixcc --ixos --replay-only` with zero C and zero `NatLib` |
| `IxOS.Stream` | Monitor-typed zero-copy streams & concurrent multi-core pipelines (`StreamMsg` pinned to real α-invariant 256-bit Ixon v5 hash `streamMsgTypeHash`, `StreamIn`/`StreamOut`, tail-recursive O(1)-stack `asciiUpperBytes` and streaming line-grep `grepStepChunk`/`grepAll` with proved `u64Lt_eq_decide`, `u8Eq_eq_decide`, `asciiUpperByte_idem`, `asciiUpperList_{eq_map,length,append,idem}`, `listHasPrefix_iff`, `listContains_iff`, `grepStepChunk_append`, `grepAll_append`, and reusable pure-Ix drivers `runStreamMap`, zero-copy `PF_R` `runStreamPass`, `runStreamStatsSink`, `runFsSource`/`runFsSourceDyn`, `runFsSink`/`runFsSinkDyn`, `runStreamGrepDyn`, and zero-copy `PF_R` 1→2 fan-out `runStreamTee`) |
| `IxOS.Shell` | 100% pure-Ix capability-native Shell (`runShellActor`) and Catalog/Store (`runCatalogActor`) actors compiled natively via `ixcc --ixos` with zero C: supports interactive & scripted sessions, `caps`/`where`/`lock`, FS verbs, zero-copy `PF_R` `analyze`, streamed > 64 KiB Store loading (`readStoreChunk` + `loadCodeChunks` up to 2 MiB), `run [--ro\|--rw\|--mock]`, and concurrent `pipe` pipelines including dynamic `PF_R` `StreamConfig` stages and zero-copy `tee` fan-out |
| `IxOS.RtM` | Primitive kernel-pure runtime-interaction monad (`RtOp`, `RtRes`, `RtM`, `Monad`, `LawfulMonad`, productive `loop`, static `UsesOnly` confinement + `head_usesOnly`), plus universe-0 `IxCC`-compilable `RtStepMachine` / `RtPureStep` (`simulates_next`, `toStepMachine_eq_next`) and packed numeric `StepReq` ABI (`decode_encode`, `encode_lt`) |
| `IxOS.Memory` | Unified OS slab pool (`allocPrivateSlab`, `setSlabUsedCells`, `releasePrivateSlab`, `transferPrivateSlab`, `freezeSlabToArena`, `addArenaRef`, `releaseArenaRef`, `moveArenaRef`, `detachForChannel`, `attachFromChannel`, `reclaimChannel`, `reclaimSip`) |
| `IxOS.Ipc` | Content-addressed typed channels (`Channel`, `ChannelTable`, `openChannel`, `enqueue`, `dequeue`, `transferSender`, `transferReceiver`, `closeChannel`, `closeSipChannels`, `halfCloseSipChannels`) |
| `IxOS.Scheduler` | Cooperative M:N round-robin fuel scheduler (`SipState`, `SipRecord` with `account`/`entryAddr`, `spawnInAccount`, `CoreExclusive`) |
| `IxOS.Monitor` | Complete pure-Ix monitor state machine `MonitorState.step` (including capability-enforced `admitCodeBy`, `lookupEntryBy`, `spawnEntryWithCaps`, `killSipBy`, `killAccountBy`, `dropCaps`, `queryMonitorStats`, Function Registry `lookupEntry`, typed `spawnEntry` with channel endpoint delegation, clean-exit half-close `exitAndReclaim`, `createAccount`, `killAccount`, `grantFsMount`, `openChanToPeer`, `recvAny`) + `MonitorState.WellFormed` |
| `IxOS.Proof` | Machine-checked monitor theorems (standard axioms only): `step_preserves_wellFormed`, `steps_preserves_wellFormed`, `step_conserves_slabs`, `transferSender_wellTyped`, `transferReceiver_wellTyped`, `halfCloseSipChannels_wellTyped`, `sendOwned_transfers_exclusive_write`, `sendFrozen_preserves_readonly`, `ipc_type_soundness`, `cross_sip_slab_reuse`, `account_slab_quota_enforced`, `grantFsMount_unique`, `fsMount_revoked_on_exit`, `fsMount_revoked_on_kill`, `killSip_reclaims_all`, `unadmitted_code_refused`, `spawnEntry_unloaded_rejected`, `init_mkUniform_wellFormed` |
| `IxOS.CapProof` | Machine-checked zero-ambient-authority capability & confinement theorems directly on `MonitorState.step` (standard axioms only): `no_cap_lookup_refused`, `no_cap_load_refused`, `no_cap_spawn_refused`, `no_cap_spawnEntry_refused`, `spawn_amplification_refused`, `spawn_non_amplification`, `spawnEntry_child_zero_caps`, `no_cap_kill_refused`, `no_cap_killAccount_refused`, `no_cap_monitorView_refused`, `dropCaps_revokes_and_monotonic`, `confined_sip_zero_control_plane`, `sipCap_toMask_ofMask`, `exitSip_revokes_caps`, `killSip_revokes_caps` |
| `IxOS.FormatProof` | Machine-checked `.ixsip` loader theorems (standard Lean axioms only): `decodeImage_encodeImage`, `validateImage_pure_no_effect_stubs`, `patchImageText_preserves_length`, `patchImageText_only_writes_disp_slots`, `admitImage_prod_rejects_devUnsigned`, `admitImage_rejects_wrong_vkHash`, `admitImage_cache_hit_skips_verifier`, `admitImage_stark_caches_for_reuse` |
| `IxOS.RtMBridge` | Direct `RtM` → `MonitorState.step` execution bridge (`stepRtM`) + `stepRtM_preserves_wellFormed_and_slabs` |
| `IxOS.ElfPack` | Pure-Ix zero-`NatLib` ELF64 `ET_REL` `.o` → `.ixsip` packager (`packElfObject`, `packElfList`, `encodeImageFast`, `validateImageFast`): canonicalizes `ixos_*` calls to `E8 00 00 00 00` + sorted `StubReloc`s, resolves internal `.text`/`.rodata` PC32 relocs with page-aligned `.rodata`, rejects forbidden symbols, validates via `validateImage` |
| `IxOS.StandaloneElf` | Pure-Ix zero-`NatLib` static Linux x86-64 ELF64 writer (`emitStandaloneElf`) reusing verified `patchImageText` so any `.ixsip` can also run directly on Linux |
| `IxOS.NativeCompile` / `ixos-compile-native` | Self-hosted 100% static zero-libc `.o → .ixsip` / `.ixsip → ELF64` compiler CLI (`IxOS/scripts/build_native_ixos_compile.sh`, `IxOS/tender/native_compile_cli.c`), compiled directly via `ixcc` (`0` undefined symbols, bit-for-bit identical to Lean `ixos-compile`) |
| `IxOS.ElfPackSip` | 100% pure-Ix live in-OS `.o → .ixsip` Packer SIP (`runElfPackActor`): reads `.o` chunks over `DirCap`, packs via `IxOS.ElfPack.packElfList` inside its multi-slab heap, writes `.ixsip` back over `DirCap`, streams it into the live Monitor via `stageCodeChunk`, and spawns the freshly packed SIP live |
| `IxOS.SelfHost.*` / `ixcc-native` | Self-hosted 100% static zero-libc 21-stage `Ixon v5 → x86-64 ELF64 / .ixsip` compiler backend (`IxOS/scripts/build_native_ixcc.sh`, `IxOS/tender/native_ixcc_cli.c`), verified to a 100% bit-for-bit Stage 2 == Stage 3 self-hosting bootstrap fixed point (`--bootstrap`) with zero Lean runtime and zero libc |
| `ixos-compile` (`IxOSCompile.Main`) | Pure-Lean CLI: `pack <in.o> -o <out.ixsip> [--entry ...] [--param <word\|frozen\|owned\|chan-send\|chan-recv>:<hex64>] [--ret <hex64>] [--standalone-elf <out.elf>]`, `elf <in.ixsip> -o <out.elf>`, `inspect <in.ixsip>` |
| `ixosd` (`IxOSDaemon.Main` + `IxOS/tender/`) | Multi-core living runtime daemon (`--cores N`, defaulting to host CPU count; `--slabs N`, `--fuel-quantum N`, `--socket PATH`, `--store-dir PATH`, `--mount PATH [--mount-ro]`, `--dev-allow-unsigned`), executing verified `MonitorState.step` on Lean's Monitor thread while $K$ CPU-pinned worker pthreads save/restore full GPR + XMM (`xmm0..xmm15`) context and run native `.pure`, `.monadic`, `.monadicStep`, and persistent-heap `.actor` `.ixsip` code |
| `ixosctl` (`IxOSCtl.Main`) | Control-plane CLI over `ixosd`'s Unix socket: `ping`, `account`, `load`, `lookup`, `spawn`, `spawn-pair`, `spawn-bidir`, `spawn-fs`, `spawn-fs-bidir`, `open-chan`, `ps`, `memstat`, `kill`, `kill-account`, `shutdown` |
| `IxOS/demos/` | Live Stage 1/2 native x86-64 SIP demos: standalone ELF64 + zero-copy IPC + typed `ixos_spawn_typed` / dynamic `ixos_open_chan` (`run_demos.sh`), **zero-C Ix → `ix` → `ixcc` (grounded) → `.ixsip` → 4-core `ixosd`** (`LeanStepApps.lean`, `LeanIpcApps.lean`, `run_lean_ixcc_demo.sh`), **real zero-copy Ix-to-Ix typed heap object sharing + Perceus FBIP in-place mutation across separately compiled `EntryKind.pure` SIPs** via `ixos_call_typed` / `IXOS_SELF_SIP` (`ExprProducer.lean`, `ExprConsumer.lean`, `BadConsumer.lean`, `run_lean_typed_obj_demo.sh`), **100% zero-C persistent-heap pure-Ix typed actors + FBIP** (`AstCacheService.lean`, `TypedOrchestrator.lean`, `run_lean_actors_demo.sh`), **100% zero-C compiler-inserted op-weighted fuel/yield preemption & runaway kill** via `ixcc --ixos-fuel` (`PreemptDemo.lean`, `run_lean_preempt_demo.sh`), **100% zero-C multi-slab dynamic heap growth (> 288 KiB live), live actor boundary compaction & cross-SIP physical slab reuse** via `ixcc --ixos` (`MultiSlabDemo.lean`, `run_lean_multislab_demo.sh`), **Stage 1 Linux host-mount FS SIP (`openat2(RESOLVE_BENEATH)`), native `IxCC` `FsReq`/`FsResp` ABI, attenuated `DirCap` delegation, zero-copy `PF_R` page cache & per-process Overlay FS swap** (`linux_fs_sip.c`, `linux_fs_demo_sips.c`, `run_linux_fs_demo.sh`), **100% pure Ix Capability Shell, Catalog/Store, FS SIPs, & typed zero-copy stream pipelines (`IxOS.Shell`, `IxOS.Stream`, `pipe`, `tee`, dynamic `StreamConfig`, > 64 KiB streamed Store loading)** (`IxShellApps.lean`, `IxFsApps.lean`, `IxStreamApps.lean`, `run_ixos_shell_demo.sh [--interactive]`), and legacy catalog shell demo (`run_shell_demo.sh [--interactive]`) |
| `IxOSTests.Main` | `#guard_msgs in #print axioms` fences, concrete upper-half non-vacuity witness (`demoInit_wellFormed`), multi-SIP `RtM` Shell+Worker scenario, and `.ixsip` positive/adversarial test suite |

## 5. Build, Test & Run Live Demos

```sh
# Build all pure-Lean libraries, proofs, compiler, daemon, and CLI (zero warnings)
nix develop --command lake -d IxOS build --wfail IxOS IxOSTests ixos-tests ixos-compile ixosd ixosctl

# Run the pure-Lean formal & executable monitor test suite
nix develop --command lake -d IxOS exe ixos-tests

# Run the end-to-end live Stage 1 demo suite:
#   - compiles hello_sip.c -> hello.ixsip + standalone zero-libc static Linux hello.elf and runs it
#   - verifies fail-closed packager rejection of libc calls & production rejection of unsigned .ixsip
#   - runs a 4-core ixosd daemon executing zero-copy FROZEN (PF_R) + OWNED (!) IPC,
#     6 concurrent cooperative spinners across 4 cores, typed `ixos_spawn_typed` (positive +
#     wrong-type & wrong-arity rejections) + dynamic `ixos_open_chan`, and isolated forcible kill
nix develop --command bash IxOS/demos/run_demos.sh

# Run the ZERO-C Lean -> ix -> ixcc (grounded) -> .ixsip -> 4-core ixosd demo:
#   - compiles FIVE pure-Lean roots (`LeanStepApps.{fibStep,echoStep}`,
#     `LeanIpcApps.{producerStep,consumerStep,launcherStep}`) directly to x86-64 with grounded
#     IxCC certification (ZERO C compiler), packs to .ixsip, and executes live:
#     arithmetic, bidirectional zero-copy FROZEN + OWNED IPC between pure-Lean SIPs, and
#     dynamic lookup + spawning of sibling Lean SIPs
nix develop --command bash IxOS/demos/run_lean_ixcc_demo.sh

# Run the REAL zero-copy Lean-to-Lean typed heap object sharing + Perceus FBIP demo:
#   - compiles THREE completely separate Lean files (`ExprProducer.lean` `ProdMod.Expr`,
#     `ExprConsumer.lean` α-equivalent `ConsMod.Arith`, and adversarial `BadConsumer.lean`
#     `BadMod.BadExpr`) via `ix` -> replay-verified `ixcc` -> `.ixsip` (`EntryKind.pure`)
#   - verifies live α-invariant 256-bit Ixon v5 type hash equality (`Expr == Arith != BadExpr`),
#     fail-closed rejection of `BadExpr`, concurrent multi-core `PF_R` (`rc = INT32_MIN`)
#     pattern-matching with zero copies/faults, and unique (`!`) `OWNED` Perceus FBIP in-place
#     mutation (`out_ptr == in_ptr`, `bump_delta == 0B`)
nix develop --command bash IxOS/demos/run_lean_typed_obj_demo.sh

# Run the 100% ZERO-C persistent-heap pure-Lean typed actors + FBIP demo:
#   - compiles FIVE completely separate Lean files (`ExprProducer.lean`, `ExprConsumer.lean`,
#     `BadConsumer.lean`, stateful `AstCacheService.lean`, and `TypedOrchestrator.lean`) via
#     `ix` -> replay-verified `ixcc` -> `.ixsip` (`:pure` & `:actor`) with ZERO C anywhere
#   - verifies live persistent-heap caching of `PF_R` AST pointers across IPC calls, direct
#     isolated `.pure` calls via `IXOS_SELF_SIP`, fail-closed adversarial hash rejection,
#     Perceus FBIP in-place mutation (`fbipOk == 1`), and 64/64 slab reclamation
nix develop --command bash IxOS/demos/run_lean_actors_demo.sh

# Run the 100% ZERO-C op-weighted fuel/yield preemption, debt-carry & runaway kill demo:
#   - compiles tight & heavy unrolled pure-Lean loops (`PreemptDemo.lean`, ZERO manual `yield`s!)
#     via `ix` -> replay-verified `ixcc --ixos-fuel` (`IxCC.X86.FuelSafepoint`: static op-weighted
#     DAG cost `subq $cost, -16(%r15); jbe slow`, 5B `imm8` for `1..127` / 8B `imm32` for `>127`)
#   - verifies 1-core fairness (`fastActor` overtakes `heavyActor` on `--cores 1`), immediate
#     mid-loop `ixosctl kill` of a 5-billion-iteration runaway loop with 64/64 slab reclamation,
#     6 concurrent tight loops migrating across 4 cores, and multi-turn signed debt-carry when
#     a heavy unrolled block (`cost > quantum`) overshoots multiple quanta
nix develop --command bash IxOS/demos/run_lean_preempt_demo.sh

# Run the 100% ZERO-C multi-slab heap growth, live boundary compaction & cross-SIP reuse demo:
#   - compiles pure-Lean heap-heavy roots (`MultiSlabDemo.lean`) via `ix` -> replay-verified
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

# Run the 100% Static Zero-Libc Self-Hosted Native IxCC Monitor (`ixosd-native`) E2E suite:
#   - compiles `IxOS.NativeMonitor` (wrapping the exact verified `IxOS.Monitor` + `IxOS.Format`
#     with 6 kernel-replayed O(N), O(1)-stack fast-path equality theorems) via `ix compile` ->
#     `ixcc compile --ixos-slab --replay-only` -> `monitor_core.o` (sole extern: `ixos_slab_alloc`)
#   - links `IxOS/.lake/build/bin/ixosd-native` (~3.2 MB) with `-static -nostdlib -no-pie` against
#     freestanding raw-syscall `nolibc/` (`start_x86_64.S`, `nolibc_pthread.c`, `nolibc_libc.c`),
#     `tender.c` (`-DIXOS_NOLIBC -DIXOS_TENDER_NO_LEAN`), `native_daemon.c`, `blake3_mini.c`, and
#     `trampoline.S` (`%fs:16` direct TCB TLS)
#   - asserts `ixosd-native` has zero `INTERP`/`DYNAMIC` segments (`ldd`: `not a dynamic executable`
#     — ZERO `libc.so.6`, `libpthread`, `ld.so`, `libleanshared`, `mimalloc`, or `libgmp`) and runs
#     all 10 live E2E demo suites (`run_demos`, `run_linux_fs_demo`, `run_lean_actors_demo`,
#     `run_lean_multislab_demo`, `run_lean_preempt_demo`, `run_ixos_shell_demo`,
#     `run_cap_steward_demo`, `run_selfhost_backend_demo`, and `run_pure_sip_fs_demo`) directly on `ixosd-native` with 64/64 slabs free!
nix develop --command bash IxOS/scripts/build_native_ixosd.sh
nix develop --command bash IxOS/demos/run_native_monitor_demo.sh

# Build & verify the 100% static zero-libc self-hosted compiler backend (`ixos-compile-native`,
# `ixcc-native` Stage 1 -> Stage 2 -> Stage 3 bit-for-bit fixpoint, and live in-OS Packer SIP):
nix develop --command bash IxOS/scripts/build_native_ixos_compile.sh
nix develop --command bash IxOS/scripts/build_native_ixcc.sh --bootstrap
nix develop --command bash IxOS/demos/run_selfhost_backend_demo.sh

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
# 1. Compile a freestanding x86-64 `.o` into `.ixsip` (+ optional standalone static Linux ELF64)
cc -c -O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
   -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
   -I IxOS/tender IxOS/demos/hello_sip.c -o /tmp/hello.o
IxOS/.lake/build/bin/ixos-compile pack /tmp/hello.o -o /tmp/hello.ixsip \
   --entry hello_main=1111111111111111111111111111111111111111111111111111111111111111:monadic \
   --standalone-elf /tmp/hello.elf
/tmp/hello.elf

# 2. Start the living multi-core runtime daemon (defaults to 1 worker thread per online CPU core)
IxOS/.lake/build/bin/ixosd --cores 4 --slabs 64 --socket /tmp/ixosd.sock --dev-allow-unsigned &

# 3. Load and run `.ixsip` programs via `ixosctl`
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock account 1000 32 100
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock load /tmp/hello.ixsip
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock spawn 0 1111111111111111111111111111111111111111111111111111111111111111
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock ps
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock memstat
IxOS/.lake/build/bin/ixosctl --socket /tmp/ixosd.sock shutdown
```
