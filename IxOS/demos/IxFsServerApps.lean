import IxOS.FsServer
import IxOS.ObjectStore

/-!
# 100% Pure-Ix Filesystem, MemFS & §2.7 BLAKE3 ObjectStore SIP Entrypoints (`IxFsServerApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in any FS or Store SIP!**):

1. `IxFsSrvMod.linuxFsStep` (`EntryKind.actor`, `linuxFsAddr`):
   100% pure-Ix Stage 1 Host-Mount Linux FS Driver SIP (replaces `linux_fs_sip.c`!). Holds the
   Monitor's unique `fsMountHolder` `IoCap`, multiplexes clients via `recvAnyChan`, enforces
   proved path confinement & monotonic RO/RW `DirCap` attenuation via `openChanPeer`, and
   serves a hardware zero-copy `PF_R` `FrozenArena` page cache via `freezeVal` + `sendChan`.
2. `IxFsSrvMod.mockFsStep` (`EntryKind.actor`, `mockFsAddr`):
   100% pure-Ix Overlay MockFS SIP (replaces `mock_fs_main` in `linux_fs_demo_sips.c`!), zero
   `IoCap`, zero Linux syscalls, serving `"from-overlay-mock-fs!"` with `PF_R` caching.
3. `IxFsSrvMod.memFsStep` (`EntryKind.actor`, `memFsAddr`):
   100% pure-Ix full writable in-memory capability VFS SIP (zero `IoCap`, zero Linux syscalls!)
   supporting CRUD, sorted `readdir`, nested RO/RW `DirCap` delegation, and `PF_R` page cache.
4. `IxFsSrvMod.objectStoreStep` (`EntryKind.actor`, `objectStoreAddr`):
   100% pure-Ix §2.7 BLAKE3 content-addressed `StoreCap` & typed-object `PF_R` persistence SIP
   persisting pointer-free `IXOB` envelopes atomically via `DirCap` and catching disk bit-flips
   (`errCorrupt = 74`) and schema mismatches (`errTypeMismatch = 71`) fail-closed.
5. `IxFsSrvMod.storeDemoClientStep` (`EntryKind.actor`, `storeDemoClientAddr`):
   100% pure-Ix E2E client verifying dynamic `mintSubdir` + `spawnTyped` of `objectStoreStep`,
   warm `PF_R` pointer equality, `evictCache` cold disk re-hash, schema mismatch rejection,
   live 1-bit disk corruption detection, and clean zero-leak shutdown.
6. `IxFsSrvMod.memFsDemoClientStep` (`EntryKind.actor`, `memFsDemoClientAddr`):
   100% pure-Ix E2E client verifying zero-syscall writable `memFsStep` CRUD, shared `PF_R`
   page-cache pointers across parent & attenuated RO `DirCap`, and 6/6 adversarial rejections.
-/

set_option autoImplicit false

namespace IxFsSrvMod

open IxOS.FsServer
open IxOS.ObjectStore

/-- 100% pure-Ix Host-Mount Linux FS Driver SIP actor entrypoint (replaces `linux_fs_sip.c`). -/
def linuxFsStep (st : LinuxFsState) (ev : FsSrvEvent) : FsSrvStep LinuxFsState :=
  runLinuxFsActor st ev

/-- 100% pure-Ix Overlay MockFS SIP actor entrypoint (replaces `mock_fs_main`). -/
def mockFsStep (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  runMockFsActor st ev

/-- 100% pure-Ix writable in-memory capability VFS SIP actor entrypoint (zero `IoCap`). -/
def memFsStep (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  runMemFsActor st ev

/-- 100% pure-Ix §2.7 BLAKE3 `StoreCap` + Typed-Object `PF_R` Cache SIP actor entrypoint. -/
def objectStoreStep (st : ObjStoreState) (ev : ObjStoreEvent) : ObjStoreStep ObjStoreState :=
  runObjectStoreActor st ev

/-- 100% pure-Ix `StoreCap` E2E test client actor entrypoint. -/
def storeDemoClientStep (st : StoreClientState) (ev : StoreClientEvent) :
    StoreClientStep StoreClientState :=
  runStoreDemoClientActor st ev

/-- 100% pure-Ix `MemFs` E2E test client actor entrypoint. -/
def memFsDemoClientStep (st : MemClientState) (ev : MemClientEvent) :
    MemClientStep MemClientState :=
  runMemFsDemoClientActor st ev

end IxFsSrvMod
