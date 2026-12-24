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

### 2.1 Position-Independent `.ixsip` Image & Load-Time `rel32` Patching

- **Canonical pre-relocation bytes (`canonicalImageBytes`)**: Contains the 96-byte fixed header
  (`"IXSP"` magic, `version = 1`, `isa`, `policy`, `entryOffset`, `minStackBytes`, `envRoot`,
  `targetAddr`, section lengths) followed by `.text`, `.rodata`, strictly sorted non-overlapping
  `relocs`, and first-order `boundaryTypes`. Every stub call in `.text` is encoded as the
  canonical 5-byte placeholder `E8 00 00 00 00` (`call rel32`).
- **Proof independence from `loadBase`**: `codeHash = BLAKE3(canonicalImageBytes)` deliberately
  excludes the `AdmissionProof` envelope and depends on zero load-time addresses, so one proof
  remains valid at any `loadBase` in the 2 GiB code window on any compatible machine.
- **Load-time patch (`patchImageText`)**: While newly mapped `.text` pages are `RW`, the tender
  checks `validateImage`, confirms `E8 00 00 00 00` at every `StubReloc`, checks that
  `stubAddr - (loadBase + off + 5)` fits in signed `Int32`, writes **only** bytes
  `[off + 1 .. off + 4]`, and immediately flips pages to `PROT_READ | PROT_EXEC` (W^X).

### 2.2 Tagged `AdmissionProof` & Content-Addressed Admission Cache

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

### 2.3 Stage 1 Living-Runtime Host Tender (`ixosd` + `ixosctl`)

The Stage 1 Linux host daemon (`ixosd`) is a single long-lived process that hosts the pure-Lean
`IxOS.Monitor` + `IxOS.Format` logic over a thin, swappable OS tender:

1. **2 GiB W^X Code Window (`mmap`)**: One contiguous `PROT_NONE` 2 GiB virtual reservation
   holding:
   - `[windowBase .. windowBase + 4 KiB)`: fixed `RX` trampoline table for the 9 runtime
     service stubs (`StubId` 0..8: `yield`, `slabAlloc`, `slabFree`, `ipcSend`, `ipcRecv`,
     `freezeArena`, `dropArena`, `io`, `exit`). Placing stubs at the start of the 2 GiB window
     guarantees every SIP `call rel32` displacement fits in signed `Int32`.
   - `[windowBase + 4 KiB .. )`: page-aligned `RX` `.text` + `R` `.rodata` slices for each
     admitted `CodeModule`, deduplicated by `codeHash`.
2. **SIP Context Block (`r15 = ctx`, exact `IxCC.Rt.Layout` compatibility)**:
   - Reuses `IxCC`'s exact 640-byte context block (`r15 = region + 64`):
     - `ctx - 64` `entrySp`, `ctx - 56` `stackLimit`, `ctx - 48` `stackBudget`,
     - `ctx - 40` `bump`, `ctx - 32` `limit`, `ctx - 24` `regionBase`,
     - `ctx - 16` `fuelRemaining` (currently reserved in `IxCC.Rt.Layout`; decremented at
       prologue/back-edge safepoints, calling `StubId.yield` when `≤ 0`),
     - `ctx + 8c` (`c = 1..71`) per-class free-list heads matching `IxCC.Rt.Rc.Classes`.
   - **Anti-spoofing rule**: `currentSipId` is **never** read from SIP-writable memory (`ctx`);
     each worker OS thread stores `currentSipId` in monitor-private thread-local storage outside
     all SIP slabs, so a SIP cannot forge another SIP's identity when calling a stub.
3. **Shared Slab Pool (`mmap` + `mprotect`)**: One pre-reserved slab arena managed by
   `IxOS.Memory`. Freezing a slab (`StubId.freezeArena`) flips its backing pages `PROT_READ`
   (`PF_R`) and marks `rc = INT32_MIN` (`0x80000000`); returning a slab to `.free` zeroes/resets
   it before handing it to any other SIP or size class.
4. **M:N Cooperative Worker Pool (`clone` / `futex` + `epoll`)**: $K$ OS worker threads dispatch
   runnable SIPs via `MonitorReq.dispatch`, enter/resume SIP stacks through the single indirect
   context-switch trampoline, yield back to `MonitorReq.yieldFuel` on fuel exhaustion, and park
   in `MonitorReq.blockRecv` on empty channels.
5. **Control Plane (`ixosctl` over Unix domain socket)**: Thin CLI talking to the living
   `ixosd` daemon (`load <.ixsip>`, `spawn <codeId>`, `open-chan <src> <dst> <typeAddr>`,
   `ps`, `memstat`, `kill <sipId>`, `shutdown`).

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
| `IxOS.Types` | 256-bit `Digest` (`4 × UInt64`), IDs, 71-class size table, `CanonicalTypeAbi`, `CodeModule`, `Payload` (`.frozen`, `.owned`, `.inlineWord`) |
| `IxOS.Format` | `.ixsip` binary image codec (`encodeImage`/`decodeImage`), structural validator (`validateImage`), load-time `call rel32` patcher (`patchImageText`), tagged `AdmissionProof`, and `AdmissionCache` (`admitImage`) |
| `IxOS.Memory` | Unified OS slab pool (`allocPrivateSlab`, `setSlabUsedCells`, `releasePrivateSlab`, `freezeSlabToArena`, `addArenaRef`, `releaseArenaRef`, `moveArenaRef`, `detachForChannel`, `attachFromChannel`, `reclaimChannel`, `reclaimSip`) |
| `IxOS.Ipc` | Content-addressed typed channels (`Channel`, `ChannelTable`, `openChannel`, `enqueue`, `dequeue`, `closeChannel`, `closeSipChannels`) |
| `IxOS.Scheduler` | Cooperative M:N round-robin fuel scheduler (`SipState`, `SipRecord`, `CoreExclusive`) |
| `IxOS.Monitor` | Complete pure-Lean monitor transition function `MonitorState.step` + `MonitorState.WellFormed` |
| `IxOS.Proof` | Machine-checked monitor theorems (standard Lean axioms only): `step_preserves_wellFormed`, `steps_preserves_wellFormed`, `step_conserves_slabs`, `sendOwned_transfers_exclusive_write`, `sendFrozen_preserves_readonly`, `ipc_type_soundness`, `cross_sip_slab_reuse`, `killSip_reclaims_all`, `unadmitted_code_refused`, `init_mkUniform_wellFormed` |
| `IxOS.FormatProof` | Machine-checked `.ixsip` loader theorems (standard Lean axioms only): `decodeImage_encodeImage`, `patchImageText_preserves_length`, `patchImageText_only_writes_disp_slots`, `admitImage_prod_rejects_devUnsigned`, `admitImage_rejects_wrong_vkHash`, `admitImage_cache_hit_skips_verifier`, `admitImage_stark_caches_for_reuse` |
| `IxOSTests.Main` | `#guard_msgs in #print axioms` fences, concrete upper-half non-vacuity witness (`demoInit_wellFormed`), and live multi-SIP & `.ixsip` positive/adversarial test scenarios |

## Build & Test

```sh
nix develop --command lake -d IxOS build --wfail IxOS IxOSTests ixos-tests
nix develop --command lake -d IxOS exe ixos-tests
```
