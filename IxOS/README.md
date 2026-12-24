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
     direct `call rel32` displacements to the five fixed runtime service stubs
     (`ixos_yield`, `ixos_slab_alloc`, `ixos_slab_free`, `ixos_ipc`, `ixos_io`).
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
     - **Optional boundary compaction:** Because pure Lean state at a clean top-level
       boundary is a self-describing, acyclic DAG rooted at one pointer, the runtime can
       defeat adversarial Swiss-cheese slab pinning by evacuating the reachable DAG into
       fresh dense slabs and releasing the old slabs—without stack maps or write barriers.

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
    interaction monad `IxOS.RtM`, lowered to direct `call rel32` into the 9 fixed `StubId`s.
  - `.monadicStep`: `IxCC.Sys.Session` X4 `StepMachine` (`init` + `step` with an empty stack
    between yields, enabling trivial single-root boundary compaction).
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
  file, IPC, or spawn rights. All authority flows strictly through explicit typed capability
  values (`LookupCap`, `LoadCap`, `SpawnCap`, `KillCap`, `IoCap`, `SendChan`, `RecvChan`)
  passed at `spawnEntry` and double-checked by the Monitor Core.
- **No `uid = 0` god user:** Boot-time administrative powers are split across minimal isolated
  system SIPs (`CodeAdmitCap`, `AccountAdminCap`, per-device `IoCap`).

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
  - *Stage 1:* compiled directly by Lean (`@[export]` C ABI) — `ixosd` runs the exact proved
    Lean monitor from day one.
  - *Stage 2:* compiled directly by `IxCC` (zero Lean runtime, zero libc).
- **Part B — Tiny Swappable Platform Tender (~600 LOC C/Rust + ~80 LOC x86-64 asm):**
  Implements only the five low-level mechanisms pure Lean cannot emit:
  1. **2 GiB W^X Code Window (`mmap` / `mprotect`)**: fixed `RX` trampoline table for the 9
     `StubId`s at `[windowBase .. windowBase + 4 KiB)`, followed by page-aligned `RX` `.text`
     + `R` `.rodata` slices for each admitted `CodeModule`.
  2. **Stub Trampolines & Coroutine `switch_stack` (~80 LOC x86-64 asm)**: saves callee-saved
     registers on the SIP stack, reads worker-private TLS `currentSipId` (never from
     SIP-writable `ctx`!), switches to the monitor stack, and invokes Part A.
  3. **SIP Context Block (`r15 = ctx`, exact `IxCC.Rt.Layout` compatibility)**: `ctx - 64`
     `entrySp`, `ctx - 56` `stackLimit`, `ctx - 48` `stackBudget`, `ctx - 40` `bump`,
     `ctx - 32` `limit`, `ctx - 24` `regionBase`, `ctx - 16` `fuelRemaining`, and
     `ctx + 8c` (`c = 1..71`) per-class free-list heads.
  4. **Shared Slab Pool (`mmap` + `mprotect`)**: real 64 KiB slabs flipped `PROT_READ` on
     `freezeSlab` and scrubbed when reassigned across `PrincipalId`s.
  5. **M:N Workers & I/O Bridge**: $K$ OS threads (`pthread`/`clone` + `futex`) + `epoll`
     bridging host `stdin`/`stdout` and Unix domain control socket (`ixosctl`) into `Chan`s.
  - *Stage 3 (bare metal):* swap **only** Part B for a ~600-LOC KVM / x86-64 Ring-0 tender
    (4-level page tables, APIC SMP, VirtIO rings) over `IxCC.Ring0.UpperHalf`.

---

## 3. Staged Roadmap ("Eating Linux From the Inside Out")

| Stage | Deliverable | Status |
| --- | --- | --- |
| **Stage 0** | Pure-Lean `IxOS` monitor state machine (`Types`, `Memory`, `Ipc`, `Scheduler`, `Monitor`), `.ixsip` wire codec / `rel32` patcher / admission cache (`Format`), and machine-checked proofs (`Proof`, `FormatProof`) | **Implemented here** (`IxOS/`) |
| **Stage 1** | Living multi-SIP Linux daemon (`ixosd` + `ixosctl`): 2 GiB W^X `.ixsip` loader, `mmap`-backed shared slab pool, `clone`/`futex` M:N worker cores, running 2+ real `ixcc`-compiled SIPs exchanging zero-copy typed pointers | Designed above; next to build |
| **Stage 2** | Compiler-inserted fuel/yield safepoints and direct `.ixsip` emission in `IxCC` (zero Linux `syscall` shell), canonical cross-SIP type ABI validator in `CompileClaim`, and native `Ring0Sip` admission | Planned |
| **Stage 3** | Pinned EP1 STARK verifier admission SIP + authenticated persistent admission cache, then swap the Linux-syscall tender for a KVM/VirtIO/bare-metal x86-64 Ring-0 tender over `IxCC.Ring0.UpperHalf` — zero Linux | Planned |

---

## 4. Modules & Proved Guarantees

| Module | Contents |
| --- | --- |
| `IxOS.Types` | 256-bit `Digest` (`4 × UInt64`), IDs, `PrincipalId` / `Account`, explicit capabilities (`LookupCap`, `LoadCap`, `SpawnCap`, `KillCap`, `IoCap`), multi-entrypoint `EntryKind` / `ParamSpec` / `EntrySpec` / `SpawnArg`, 71-class size table, `CodeModule`, `Payload` |
| `IxOS.Format` | Multi-entrypoint `.ixsip` binary codec (`encodeImage`/`decodeImage`), structural validator (`validateImage` with pure-module stub restriction), load-time `call rel32` patcher (`patchImageText`), tagged `AdmissionProof`, and `AdmissionCache` (`admitImage`) |
| `IxOS.RtM` | Primitive kernel-pure runtime-interaction monad (`RtOp`, `RtRes`, `RtM`, `Monad`, `LawfulMonad`, productive `loop`, static `UsesOnly` confinement + `head_usesOnly`) |
| `IxOS.Memory` | Unified OS slab pool (`allocPrivateSlab`, `setSlabUsedCells`, `releasePrivateSlab`, `transferPrivateSlab`, `freezeSlabToArena`, `addArenaRef`, `releaseArenaRef`, `moveArenaRef`, `detachForChannel`, `attachFromChannel`, `reclaimChannel`, `reclaimSip`) |
| `IxOS.Ipc` | Content-addressed typed channels (`Channel`, `ChannelTable`, `openChannel`, `enqueue`, `dequeue`, `closeChannel`, `closeSipChannels`) |
| `IxOS.Scheduler` | Cooperative M:N round-robin fuel scheduler (`SipState`, `SipRecord` with `account`/`entryAddr`, `spawnInAccount`, `CoreExclusive`) |
| `IxOS.Monitor` | Complete pure-Lean monitor state machine `MonitorState.step` (including Function Registry `lookupEntry`, typed `spawnEntry`, `createAccount`, `killAccount`) + `MonitorState.WellFormed` |
| `IxOS.Proof` | Machine-checked monitor theorems (standard Lean axioms only): `step_preserves_wellFormed`, `steps_preserves_wellFormed`, `step_conserves_slabs`, `sendOwned_transfers_exclusive_write`, `sendFrozen_preserves_readonly`, `ipc_type_soundness`, `cross_sip_slab_reuse`, `killSip_reclaims_all`, `unadmitted_code_refused`, `spawnEntry_unloaded_rejected`, `init_mkUniform_wellFormed` |
| `IxOS.FormatProof` | Machine-checked `.ixsip` loader theorems (standard Lean axioms only): `decodeImage_encodeImage`, `validateImage_pure_no_effect_stubs`, `patchImageText_preserves_length`, `patchImageText_only_writes_disp_slots`, `admitImage_prod_rejects_devUnsigned`, `admitImage_rejects_wrong_vkHash`, `admitImage_cache_hit_skips_verifier`, `admitImage_stark_caches_for_reuse` |
| `IxOS.RtMBridge` | Direct `RtM` → `MonitorState.step` execution bridge (`stepRtM`) + `stepRtM_preserves_wellFormed_and_slabs` |
| `IxOSTests.Main` | `#guard_msgs in #print axioms` fences, concrete upper-half non-vacuity witness (`demoInit_wellFormed`), multi-SIP `RtM` Shell+Worker scenario, and `.ixsip` positive/adversarial test suite |

## Build & Test

```sh
nix develop --command lake -d IxOS build --wfail IxOS IxOSTests ixos-tests
nix develop --command lake -d IxOS exe ixos-tests
```
