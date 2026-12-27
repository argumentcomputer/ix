import IxOS.Types

/-!
# Thin FFI Boundary Between Verified Lean Monitor and Stage 1 Multi-Core Linux Tender

All Lean calls run strictly on the **single main Monitor thread** (100% single-threaded Lean
heap ownership); the $K$ OS worker threads (one per CPU core) and Unix-socket control thread
live in `IxOS/tender/tender.c` + `trampoline.S` and submit flat `TenderReq` RPCs over a
mutex+condvar mailbox.
-/

set_option autoImplicit false

namespace IxOSDaemon

/-- Flat RPC request received by the Lean Monitor reactor from either a worker CPU core
executing a SIP stub or the `ixosctl` Unix-socket thread. -/
structure TenderReq where
  reqId   : UInt64
  kind    : UInt32
  coreId  : UInt64
  sipId   : UInt64
  a0      : UInt64
  a1      : UInt64
  a2      : UInt64
  a3      : UInt64
  a4      : UInt64
  a5      : UInt64
  payload : ByteArray
  deriving Inhabited

/-- Request kind constants shared verbatim with `IxOS/tender/tender.c`. -/
def reqDispatch    : UInt32 := 1
def reqYield       : UInt32 := 2
def reqSlabAlloc   : UInt32 := 3
def reqSlabFree    : UInt32 := 4
def reqIpcSend     : UInt32 := 5
def reqIpcRecv     : UInt32 := 6
def reqFreezeArena : UInt32 := 7
def reqDropArena   : UInt32 := 8
def reqExitSip     : UInt32 := 9
def reqLookupEntry : UInt32 := 10
def reqSpawn       : UInt32 := 11
def reqKillSip     : UInt32 := 12
def reqLoadCode    : UInt32 := 13
def reqOpenChan     : UInt32 := 14
def reqSpawnTyped   : UInt32 := 15
def reqIpcRecvAny   : UInt32 := 16
def reqOpenChanPeer : UInt32 := 17
def reqDropCaps     : UInt32 := 18
def reqMonitorStats : UInt32 := 19
def reqGpuPinSlab   : UInt32 := 20
def reqGpuUnpinSlab : UInt32 := 21
def reqNetPinSlab   : UInt32 := 22
def reqNetUnpinSlab : UInt32 := 23
def reqCtlLine      : UInt32 := 100
def reqShutdown     : UInt32 := 255

/-- Slab hardware protection modes for `tenderSlabProtect`. -/
def protNone : UInt64 := 0 -- `.inTransit` / `.gpuDma` (hardware-faults on stray CPU access!)
def protRead : UInt64 := 1 -- `.frozenArena` / `.netDma` (`PF_R` read-only across all cores!)
def protRW   : UInt64 := 2 -- `.sipPrivate` / `.free`

/-- Query host online CPU count (`sysconf(_SC_NPROCESSORS_ONLN)`). -/
@[extern "ixos_tender_nproc"]
opaque tenderNproc : Unit → IO UInt64

/-- Start the living-runtime platform tender: reserve 2 GiB W^X code window + 15 fixed `RX`
stub trampolines, reserve `numSlabs × 65536` shared slab pool, start `numCores` worker
pthreads (one per core), and start the Unix domain socket server at `socketPath`.
`storeDir` optionally confines `IXOS_IO_READ_STORE` lookups to flat files in one directory.
Returns `(windowBase, poolBase)`. -/
@[extern "ixos_tender_start"]
opaque tenderStart (numCores numSlabs : UInt64) (socketPath : @& String)
    (storeDir : @& String) : IO (UInt64 × UInt64)

/-- Configure the cooperative fuel quantum refilled into `[r15 - 16]` (`fuelRemaining`) on
SIP startup and every compiler-inserted `ixos_yield` safepoint. -/
@[extern "ixos_tender_set_fuel_quantum"]
opaque tenderSetFuelQuantum (quantum : UInt64) : IO Unit

/-- Open the Stage 1 Linux `--mount` root directory (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`)
for kernel-enforced `openat2(RESOLVE_BENEATH)` access by the unique `fsMountHolder` SIP.
Returns `1` on success, `0` on failure. -/
@[extern "ixos_tender_set_mount"]
opaque tenderSetMount (mountDir : @& String) (readOnly : UInt8) : IO UInt8

/-- Synchronize `MonitorState.fsMountHolder` into the platform tender so only that exact
`SipId` can invoke `IXOS_IO_FS_*` operations (all other SIPs receive `-EPERM`). -/
@[extern "ixos_tender_set_fs_holder"]
opaque tenderSetFsHolder (hasHolder : UInt8) (sipId : UInt64) : IO Unit

/-- Configure Stage 1 Linux host-network policy (`--net-loopback` / `--net-allow-all` and
`--net-port-range MIN:MAX`). Returns `1` on success, `0` on invalid bounds. -/
@[extern "ixos_tender_set_net_config"]
opaque tenderSetNetConfig (enabled allowExternal : UInt8) (portMin portMax : UInt64) : IO UInt8

/-- Synchronize `MonitorState.netHolder` into the platform tender so only that exact
`SipId` can invoke `IXOS_IO_NET_*` operations (revoking or changing the holder immediately
closes all host sockets; all other SIPs receive `-EPERM`). -/
@[extern "ixos_tender_set_net_holder"]
opaque tenderSetNetHolder (hasHolder : UInt8) (sipId : UInt64) : IO Unit

/-- Open or reset the Stage 1 GPU device (`/dev/dri/renderD128` or `"sw"` for software SIMT)
for capability-confined access by the unique `gpuHolder` SIP.
Returns `1` on success, `0` on failure. -/
@[extern "ixos_tender_set_gpu_dev"]
opaque tenderSetGpuDev (devPath : @& String) : IO UInt8

/-- Synchronize `MonitorState.gpuHolder` into the platform tender so only that exact
`SipId` can invoke `IXOS_IO_GPU_*` operations (all other SIPs receive `-EPERM`). -/
@[extern "ixos_tender_set_gpu_holder"]
opaque tenderSetGpuHolder (hasHolder : UInt8) (sipId : UInt64) : IO Unit

/-- Block until a worker core or `ixosctl` client posts a request to the Monitor mailbox. -/
@[extern "ixos_tender_next_req"]
opaque tenderNextReq : Unit → IO TenderReq

/-- Deliver a Monitor reply to `reqId`; if `wakeWorkers = 1`, broadcast `runnable_cv` so idle
worker cores wake immediately. -/
@[extern "ixos_tender_reply"]
opaque tenderReply (reqId : UInt64) (status : Int64) (r0 r1 r2 : UInt64)
    (text : @& String) (wakeWorkers : UInt8) : IO Unit

/-- Query the next page-aligned `loadBase` inside the 2 GiB W^X code window. -/
@[extern "ixos_tender_next_load_base"]
opaque tenderNextLoadBase : Unit → IO UInt64

/-- Map pre-patched `.text` (`PROT_READ | PROT_EXEC`) and `.rodata` (`PROT_READ`) at `loadBase`
inside the 2 GiB code window. Returns `1` on success, `0` on failure. -/
@[extern "ixos_tender_map_module"]
opaque tenderMapModule (loadBase : UInt64) (patchedText : @& ByteArray)
    (rodata : @& ByteArray) : IO UInt8

/-- Apply hardware `mprotect` to physical slab `slabIdx` (`0=NONE, 1=R, 2=RW`), optionally
scrubbing all 65,536 bytes to zero first (`scrub = 1`). -/
@[extern "ixos_tender_slab_protect"]
opaque tenderSlabProtect (slabIdx protMode : UInt64) (scrub : UInt8) : IO Unit

/-- Allocate a guarded coroutine stack and build the initial `SipFrame` for `sipId` entering
`entryAddr` with `r15 = regionBase + 64` and initial argument registers `a0..a4`.
When `entryKind = 2` (`.monadicStep`), bootstraps the native `IxCC.Exe.Machine` / `RtStepMachine`
runner driving `cx_init` + `step(region, state, event)` with newline-separated `argBlob`.
Returns `stackBase` (`0` on failure). -/
@[extern "ixos_tender_prepare_sip"]
opaque tenderPrepareSip (sipId entryAddr initAddr regionBase stackSize : UInt64)
    (a0 a1 a2 a3 a4 entryKind : UInt64) (argBlob : @& String) : IO UInt64

/-- Mark `sipId` terminated in the tender execution table (stack reclaimed when off-core). -/
@[extern "ixos_tender_destroy_sip"]
opaque tenderDestroySip (sipId : UInt64) : IO Unit

/-- Compute the 256-bit BLAKE3 digest of `bytes` as `(w0, w1, w2, w3)` little-endian lanes. -/
@[extern "ixos_tender_blake3"]
opaque tenderBlake3 (bytes : @& ByteArray) : IO (UInt64 × UInt64 × UInt64 × UInt64)

/-- Cleanly stop all worker cores and the Unix socket thread and unlink the socket. -/
@[extern "ixos_tender_stop"]
opaque tenderStop : Unit → IO Unit

/-- Thin Unix-socket client helper for `ixosctl`: send `line` to `socketPath` and return reply. -/
@[extern "ixos_ctl_send"]
opaque ctlSend (socketPath : @& String) (line : @& String) : IO String

end IxOSDaemon
