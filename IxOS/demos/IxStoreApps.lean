import IxOS.FsServer
import IxOS.IxStore

/-!
# 100% Pure-Ix JJ-Like `PreIxon` `IxStore` SIP Entrypoints (`IxStoreApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc-native compile --ixos` -> `ixos-compile-native pack` (**ZERO C in any SIP!**):

1. `IxStoreMod.ixStoreStep` (`EntryKind.actor`, `ixStoreAddr`):
   100% pure-Ix typed Jujutsu-like semantic VCS SIP over `PreIxon` running inside `ixFS`
   (works over both zero-syscall `MemFS` and host-mounted `LinuxFS --mount`).
2. `IxStoreMod.ixStoreDemoClientStep` (`EntryKind.actor`, `ixStoreDemoClientAddr`):
   9-stage live verification client exercising α-equivalence deduplication, zero-copy `PF_R`
   typed `PreDecl` pointer invariance, parallel non-overlapping edits + automatic descendant
   rebasing with stable `changeId`, first-class semantic conflicts + resolution, reverse
   dependencies + cascading semantic rename, JJ Operation Log `undo`, and `views/default.ixp`
   materialization inside `ixFS`.
3. `IxStoreMod.memFsStep` / `IxStoreMod.linuxFsStep`:
   Re-exported pure-Ix `ixFS` server actors so the entire stack compiles from one `.ixe`.
-/

set_option autoImplicit false

namespace IxStoreMod

open IxOS.FsServer
open IxOS.IxStore

def memFsStep (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  runMemFsActor st ev

def linuxFsStep (st : LinuxFsState) (ev : FsSrvEvent) : FsSrvStep LinuxFsState :=
  runLinuxFsActor st ev

def ixStoreStep (st : IxStoreState) (ev : IxStoreEvent) : IxStoreStep IxStoreState :=
  runIxStoreActor st ev

def ixStoreDemoClientStep (st : IxStoreClientState) (ev : IxStoreClientEvent) :
    IxStoreClientStep IxStoreClientState :=
  runIxStoreDemoClientActor st ev

end IxStoreMod
