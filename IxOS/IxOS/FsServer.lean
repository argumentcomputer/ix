import IxOS.FsCore

/-!
# `IxOS.FsServer` — 100% Pure-Ix Host-Mount Linux FS, In-Memory VFS & Overlay MockFS SIPs

Implements three 100% pure-Ix filesystem service actors compiled via `ix` -> `ixcc --ixos`
(zero C, zero `NatLib`, zero `sorry`/`partial`/`unsafe`) speaking the canonical native-`IxCC`
`FsReq` / `FsResp` wire protocol (`IxOS.Fs`) over the extended actor ABI (`IxOS.FsAbi`):

1. **`runLinuxFsActor`** — 100% pure-Ix drop-in replacement for `IxOS/demos/linux_fs_sip.c`.
   Holds the Monitor's `fsMountHolder` `IoCap` (`--mount <host_dir>`), multiplexes up to 32
   attenuated client `MountCap` handles via `recvAnyChan` (auto-reclaiming slots on EOF
   `-104`), delegates strictly confined RO/RW subtrees via `openChanPeer` + `mintAttenuatedCap`
   with zero `SipId` disclosure, and serves repeat file reads zero-copy from a bounded 16-slot
   `PF_R` `FrozenArena` page cache (`freezeVal` + `lookupCache`), automatically invalidating
   cached paths on `write`, `unlink`, and `rename`.
2. **`runMemFsActor`** — 100% pure-Ix writable in-memory capability VFS SIP (`emptyMemTree`,
   `rootWritable := true`, ZERO `IoCap`, ZERO Linux syscalls). Supports all `FsReq` operations,
   attenuated `mintSubdir` delegation, multi-client `recvAnyChan`, and zero-copy `PF_R` read
   caching via `runMemFsEngine`.
3. **`runMockFsActor`** — 100% pure-Ix read-only overlay MockFS SIP (`initialMockTree` with
   `hello.txt` = `"from-overlay-mock-fs!"`, `rootWritable := false`, ZERO `IoCap`, ZERO Linux
   syscalls) sharing `runMemFsEngine`.
-/

set_option autoImplicit false

namespace IxOS.FsServer

open IxOS.Fs IxOS.Abi IxOS.FsAbi IxOS.FsCore

/-! ## 1. Type Aliases -/

/-- Event delivered to pure-Ix filesystem server actors (`FsReq` requests, `FsResp` replies). -/
abbrev FsSrvEvent := FsServerEvent FsReq FsResp FsResp

/-- Step returned by pure-Ix filesystem server actors (`FsResp` replies on primary/aux channels). -/
abbrev FsSrvStep (S : Type) := FsServerStep S FsResp FsResp

/-! ## 2. Actor 1: 100% Pure-Ix Host-Mount Linux FS Driver SIP (`runLinuxFsActor`) -/

/-- Persistent state machine for `runLinuxFsActor`.
Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`), matching `ixos_actor_entry`'s
startup `state_word = 1ULL`. -/
inductive LinuxFsState where
  | init
  | afterCh0
  | afterCh1        (rootReq : UInt64)
  | waitReq         (caps : List MountCap) (cache : List PageCacheEntry)
  | afterStat       (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
  | afterReadStat   (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
                    (hpath : String) (offset len : UInt64)
  | afterReadIo     (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
                    (hpath : String) (offset want fileSize mtime : UInt64)
  | afterReadFreeze (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
                    (hpath : String) (offset want fileSize mtime : UInt64)
  | afterWrite      (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
  | afterReaddir    (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
  | afterUnit       (caps : List MountCap) (cache : List PageCacheEntry) (respCid : UInt64)
  | afterMintStat   (caps : List MountCap) (cache : List PageCacheEntry) (cap : MountCap)
                    (relPath : String) (wantW : Bool)
  | afterMintReqCh  (caps : List MountCap) (cache : List PageCacheEntry) (cap : MountCap)
                    (relPath : String) (wantW : Bool)
  | afterMintRespCh (caps : List MountCap) (cache : List PageCacheEntry) (cap : MountCap)
                    (relPath : String) (wantW : Bool) (subReq : UInt64)
  | afterSend       (caps : List MountCap) (cache : List PageCacheEntry) (quitAfter : Bool)

/-- Wait for the next request across all active `MountCap` request channels, or exit `0`
once every client channel has closed. -/
def linuxRecvNext (caps : List MountCap) (cache : List PageCacheEntry) :
    FsSrvStep LinuxFsState :=
  match caps with
  | [] => FsServerStep.exit 0
  | _ :: _ =>
    FsServerStep.recvAnyChan (watchCids caps) fsReqHash 2 (LinuxFsState.waitReq caps cache)

/-- Send a typed `FsResp` on `respCid` and continue to `afterSend`. -/
def linuxReply (caps : List MountCap) (cache : List PageCacheEntry)
    (respCid : UInt64) (resp : FsResp) (quitAfter : Bool := false) :
    FsSrvStep LinuxFsState :=
  FsServerStep.sendChan respCid fsRespHash resp (LinuxFsState.afterSend caps cache quitAfter)

/-- Dispatch a single decoded `FsReq` arriving on capability handle `cap` for the host-mount
Linux FS driver SIP. -/
def linuxDispatchReq (caps : List MountCap) (cache : List PageCacheEntry)
    (cap : MountCap) (req : FsReq) : FsSrvStep LinuxFsState :=
  match req with
  | FsReq.quit _ =>
    if !canQuit cap then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else
      linuxReply caps cache cap.respCid (FsResp.okUnit 0) true
  | FsReq.stat path =>
    match resolveUnderPrefix cap.prefix path with
    | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
    | some hpath =>
      FsServerStep.hostFsStat hpath (LinuxFsState.afterStat caps cache cap.respCid)
  | FsReq.read path offset len =>
    match resolveUnderPrefix cap.prefix path with
    | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
    | some hpath =>
      FsServerStep.hostFsStat hpath
        (LinuxFsState.afterReadStat caps cache cap.respCid hpath offset len)
  | FsReq.write path offset flags data =>
    if !canMutate cap then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else
      match resolveChildUnderPrefix cap.prefix path with
      | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
      | some hpath =>
        let cache' := invalidatePath cache hpath
        FsServerStep.hostFsWrite hpath offset flags data
          (LinuxFsState.afterWrite caps cache' cap.respCid)
  | FsReq.readdir path =>
    match resolveUnderPrefix cap.prefix path with
    | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
    | some hpath =>
      FsServerStep.hostFsReaddir hpath (LinuxFsState.afterReaddir caps cache cap.respCid)
  | FsReq.mkdir path =>
    if !canMutate cap then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else
      match resolveChildUnderPrefix cap.prefix path with
      | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
      | some hpath =>
        FsServerStep.hostFsMkdir hpath (LinuxFsState.afterUnit caps cache cap.respCid)
  | FsReq.unlink path isDir =>
    if !canMutate cap then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else
      match resolveChildUnderPrefix cap.prefix path with
      | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
      | some hpath =>
        let cache' := invalidatePath cache hpath
        FsServerStep.hostFsUnlink hpath isDir (LinuxFsState.afterUnit caps cache' cap.respCid)
  | FsReq.rename oldPath newPath =>
    if !canMutate cap then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else
      match resolveChildUnderPrefix cap.prefix oldPath with
      | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
      | some h1 =>
        match resolveChildUnderPrefix cap.prefix newPath with
        | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
        | some h2 =>
          let cache' := invalidateAll cache
          FsServerStep.hostFsRename h1 h2 (LinuxFsState.afterUnit caps cache' cap.respCid)
  | FsReq.mintSubdir path writable =>
    let wantW := !u64Eq writable 0
    if wantW && !cap.writable then
      linuxReply caps cache cap.respCid (FsResp.err errAcces)
    else if !u64LtFull (listLenU64 caps) maxMountCaps then
      linuxReply caps cache cap.respCid (FsResp.err errMFile)
    else
      match resolveUnderPrefix cap.prefix path with
      | none => linuxReply caps cache cap.respCid (FsResp.err errAcces)
      | some hpath =>
        FsServerStep.hostFsStat hpath
          (LinuxFsState.afterMintStat caps cache cap path wantW)

/-- 100% pure-Ix Host-Mount Linux FS Driver SIP entrypoint (`EntryKind.actor`).
Exact drop-in replacement for `IxOS/demos/linux_fs_sip.c`, holding the Monitor's
`fsMountHolder` `IoCap` and serving multi-client `FsReq` RPCs with attenuated subtree
delegation (`mintSubdir`) and zero-copy `PF_R` page caching (`freezeVal`). -/
def runLinuxFsActor (st : LinuxFsState) (ev : FsSrvEvent) : FsSrvStep LinuxFsState :=
  match st with
  | LinuxFsState.init =>
    FsServerStep.getChanId 0 LinuxFsState.afterCh0
  | LinuxFsState.afterCh0 =>
    match ev with
    | FsServerEvent.okWord rootReq =>
      FsServerStep.getChanId 1 (LinuxFsState.afterCh1 rootReq)
    | _ =>
      FsServerStep.exit 1
  | LinuxFsState.afterCh1 rootReq =>
    match ev with
    | FsServerEvent.okWord rootResp =>
      let caps := [rootMountCap rootReq rootResp true]
      linuxRecvNext caps []
    | _ =>
      FsServerStep.exit 1
  | LinuxFsState.waitReq caps cache =>
    match ev with
    | FsServerEvent.err code =>
      if u64Eq (code >>> 32) 1 then
        let closedCid := code &&& 0xFFFFFFFF
        let caps' := removeCapByReq caps closedCid
        linuxRecvNext caps' cache
      else
        FsServerStep.exit 0
    | FsServerEvent.okObj req readyCid =>
      match findCapByReq caps readyCid with
      | none => linuxRecvNext caps cache
      | some cap => linuxDispatchReq caps cache cap req
    | _ =>
      linuxRecvNext caps cache
  | LinuxFsState.afterStat caps cache respCid =>
    match ev with
    | FsServerEvent.okReply statResp _ =>
      linuxReply caps cache respCid statResp
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterReadStat caps cache respCid hpath offset len =>
    match ev with
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | FsServerEvent.okReply (FsResp.okStat kind sz mtime) _ =>
      if !u64Eq kind kindFile then
        linuxReply caps cache respCid (FsResp.err errIsDir)
      else
        let want :=
          if u64Eq len 0 || u64LtFull maxChunkBytes len then maxChunkBytes else len
        match lookupCache cache hpath offset want sz mtime with
        | some cachedResp =>
          linuxReply caps cache respCid cachedResp
        | none =>
          let avail    := if u64LtFull offset sz then sz - offset else 0
          let allocLen := if u64LtFull want avail then want else avail
          if u64Eq allocLen 0 then
            FsServerStep.freezeVal fsRespHash (FsResp.okBytes sz mtime ByteArray.empty)
              (LinuxFsState.afterReadFreeze caps cache respCid hpath offset want sz mtime)
          else
            FsServerStep.hostFsRead hpath offset allocLen
              (LinuxFsState.afterReadIo caps cache respCid hpath offset want sz mtime)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterReadIo caps cache respCid hpath offset want sz mtime =>
    match ev with
    | FsServerEvent.okBytes bs _ =>
      FsServerStep.freezeVal fsRespHash (FsResp.okBytes sz mtime bs)
        (LinuxFsState.afterReadFreeze caps cache respCid hpath offset want sz mtime)
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterReadFreeze caps cache respCid hpath offset want sz mtime =>
    match ev with
    | FsServerEvent.okReply frozenResp _ =>
      let entry : PageCacheEntry :=
        { hostPath := hpath
          offset   := offset
          reqLen   := want
          fileSize := sz
          mtime    := mtime
          resp     := frozenResp }
      let cache' := insertCache maxPageCache cache entry
      linuxReply caps cache' respCid frozenResp
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errNoMem)
  | LinuxFsState.afterWrite caps cache respCid =>
    match ev with
    | FsServerEvent.okWord n =>
      linuxReply caps cache respCid (FsResp.okWrite n)
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterReaddir caps cache respCid =>
    match ev with
    | FsServerEvent.okBytes bs len =>
      linuxReply caps cache respCid (FsResp.okBytes len 0 bs)
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterUnit caps cache respCid =>
    match ev with
    | FsServerEvent.okWord _ =>
      linuxReply caps cache respCid (FsResp.okUnit 0)
    | FsServerEvent.err e =>
      linuxReply caps cache respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache respCid (FsResp.err errInval)
  | LinuxFsState.afterMintStat caps cache cap relPath wantW =>
    match ev with
    | FsServerEvent.err e =>
      linuxReply caps cache cap.respCid (FsResp.err e)
    | FsServerEvent.okReply (FsResp.okStat kind _ _) _ =>
      if !u64Eq kind kindDir then
        linuxReply caps cache cap.respCid (FsResp.err errNotDir)
      else
        FsServerStep.openChanPeer cap.reqCid 0 fsReqHash 4
          (LinuxFsState.afterMintReqCh caps cache cap relPath wantW)
    | _ =>
      linuxReply caps cache cap.respCid (FsResp.err errInval)
  | LinuxFsState.afterMintReqCh caps cache cap relPath wantW =>
    match ev with
    | FsServerEvent.okWord subReq =>
      FsServerStep.openChanPeer cap.reqCid 1 fsRespHash 4
        (LinuxFsState.afterMintRespCh caps cache cap relPath wantW subReq)
    | _ =>
      linuxReply caps cache cap.respCid (FsResp.err errNoMem)
  | LinuxFsState.afterMintRespCh caps cache cap relPath wantW subReq =>
    match ev with
    | FsServerEvent.okWord subResp =>
      match mintAttenuatedCap caps cap relPath wantW subReq subResp with
      | Except.ok newCap =>
        let caps' := addCap caps newCap
        linuxReply caps' cache cap.respCid (FsResp.okSubdir subReq subResp)
      | Except.error e =>
        linuxReply caps cache cap.respCid (FsResp.err e)
    | _ =>
      linuxReply caps cache cap.respCid (FsResp.err errNoMem)
  | LinuxFsState.afterSend caps cache quitAfter =>
    if quitAfter then
      FsServerStep.exit 0
    else
      linuxRecvNext caps cache

/-! ## 3. Actors 2 & 3: Pure-Ix In-Memory Capability VFS (`runMemFsActor`) & Overlay MockFS (`runMockFsActor`) -/

/-- Persistent state machine for `runMemFsEngine` (`runMemFsActor` and `runMockFsActor`).
Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`), matching `ixos_actor_entry`'s
startup `state_word = 1ULL`. -/
inductive MemFsState where
  | init
  | afterCh0
  | afterCh1        (rootReq : UInt64)
  | waitReq         (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
  | afterReadFreeze (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
                    (respCid : UInt64) (hpath : String) (offset want fileSize mtime : UInt64)
  | afterMintReqCh  (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
                    (cap : MountCap) (relPath : String) (wantW : Bool)
  | afterMintRespCh (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
                    (cap : MountCap) (relPath : String) (wantW : Bool) (subReq : UInt64)
  | afterSend       (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
                    (quitAfter : Bool)

/-- Wait for the next request across all active in-memory `MountCap` channels, or exit `0`
once every client channel has closed. -/
def memRecvNext (caps : List MountCap) (cache : List PageCacheEntry)
    (tree : MemFsTree) : FsSrvStep MemFsState :=
  match caps with
  | [] => FsServerStep.exit 0
  | _ :: _ =>
    FsServerStep.recvAnyChan (watchCids caps) fsReqHash 2 (MemFsState.waitReq caps cache tree)

/-- Send a typed `FsResp` on `respCid` and continue to `MemFsState.afterSend`. -/
def memReply (caps : List MountCap) (cache : List PageCacheEntry) (tree : MemFsTree)
    (respCid : UInt64) (resp : FsResp) (quitAfter : Bool := false) :
    FsSrvStep MemFsState :=
  FsServerStep.sendChan respCid fsRespHash resp (MemFsState.afterSend caps cache tree quitAfter)

/-- Dispatch a single decoded `FsReq` arriving on capability handle `cap` against `tree`
(zero `IoCap`, zero Linux syscalls). -/
def memDispatchReq (caps : List MountCap) (cache : List PageCacheEntry)
    (tree : MemFsTree) (cap : MountCap) (req : FsReq) : FsSrvStep MemFsState :=
  match req with
  | FsReq.quit _ =>
    if canQuit cap then
      memReply caps cache tree cap.respCid (FsResp.okUnit 0) true
    else
      memReply caps cache tree cap.respCid (FsResp.err errAcces)
  | FsReq.read path offset len =>
    match resolveUnderPrefix cap.prefix path with
    | none => memReply caps cache tree cap.respCid (FsResp.err errAcces)
    | some hpath =>
      match memStat tree hpath with
      | FsResp.okStat kind sz mtime =>
        if !u64Eq kind kindFile then
          memReply caps cache tree cap.respCid (FsResp.err errIsDir)
        else
          let want :=
            if u64Eq len 0 || u64LtFull maxChunkBytes len then maxChunkBytes else len
          match lookupCache cache hpath offset want sz mtime with
          | some cachedResp =>
            memReply caps cache tree cap.respCid cachedResp
          | none =>
            match memRead tree hpath offset len with
            | FsResp.okBytes rsz rmtime bs =>
              FsServerStep.freezeVal fsRespHash (FsResp.okBytes rsz rmtime bs)
                (MemFsState.afterReadFreeze caps cache tree cap.respCid hpath offset want rsz rmtime)
            | resp =>
              memReply caps cache tree cap.respCid resp
      | resp =>
        memReply caps cache tree cap.respCid resp
  | FsReq.mintSubdir path writable =>
    let wantW := !u64Eq writable 0
    if wantW && !cap.writable then
      memReply caps cache tree cap.respCid (FsResp.err errAcces)
    else if !u64LtFull (listLenU64 caps) maxMountCaps then
      memReply caps cache tree cap.respCid (FsResp.err errMFile)
    else
      match resolveUnderPrefix cap.prefix path with
      | none => memReply caps cache tree cap.respCid (FsResp.err errAcces)
      | some hpath =>
        match memStat tree hpath with
        | FsResp.okStat kind _ _ =>
          if !u64Eq kind kindDir then
            memReply caps cache tree cap.respCid (FsResp.err errNotDir)
          else
            FsServerStep.openChanPeer cap.reqCid 0 fsReqHash 4
              (MemFsState.afterMintReqCh caps cache tree cap path wantW)
        | FsResp.err e =>
          memReply caps cache tree cap.respCid (FsResp.err e)
        | _ =>
          memReply caps cache tree cap.respCid (FsResp.err errNoEnt)
  | FsReq.write path _ _ _ =>
    let (tree', resp) := memFsDispatch tree cap req
    let cache' :=
      if canMutate cap then
        match resolveChildUnderPrefix cap.prefix path with
        | some hpath => invalidatePath cache hpath
        | none => cache
      else
        cache
    memReply caps cache' tree' cap.respCid resp
  | FsReq.unlink path _ =>
    let (tree', resp) := memFsDispatch tree cap req
    let cache' :=
      if canMutate cap then
        match resolveChildUnderPrefix cap.prefix path with
        | some hpath => invalidatePath cache hpath
        | none => cache
      else
        cache
    memReply caps cache' tree' cap.respCid resp
  | FsReq.rename _ _ =>
    let (tree', resp) := memFsDispatch tree cap req
    let cache' := if canMutate cap then invalidateAll cache else cache
    memReply caps cache' tree' cap.respCid resp
  | FsReq.stat _ =>
    let (tree', resp) := memFsDispatch tree cap req
    memReply caps cache tree' cap.respCid resp
  | FsReq.readdir _ =>
    let (tree', resp) := memFsDispatch tree cap req
    memReply caps cache tree' cap.respCid resp
  | FsReq.mkdir _ =>
    let (tree', resp) := memFsDispatch tree cap req
    memReply caps cache tree' cap.respCid resp

/-- Unified 100% pure-Ix in-memory capability VFS actor engine (ZERO `IoCap`, ZERO Linux
syscalls). Parameterized by `initialTree` and `rootWritable`, serving multi-client `FsReq`
RPCs via `IxOS.FsCore`, attenuated `mintSubdir` delegation via `openChanPeer`, and zero-copy
`PF_R` read caching via `freezeVal`. -/
def runMemFsEngine (initialTree : MemFsTree) (rootWritable : Bool)
    (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  match st with
  | MemFsState.init =>
    FsServerStep.getChanId 0 MemFsState.afterCh0
  | MemFsState.afterCh0 =>
    match ev with
    | FsServerEvent.okWord rootReq =>
      FsServerStep.getChanId 1 (MemFsState.afterCh1 rootReq)
    | _ =>
      FsServerStep.exit 1
  | MemFsState.afterCh1 rootReq =>
    match ev with
    | FsServerEvent.okWord rootResp =>
      let caps := [rootMountCap rootReq rootResp rootWritable]
      memRecvNext caps [] initialTree
    | _ =>
      FsServerStep.exit 1
  | MemFsState.waitReq caps cache tree =>
    match ev with
    | FsServerEvent.err code =>
      if u64Eq (code >>> 32) 1 then
        let closedCid := code &&& 0xFFFFFFFF
        let caps' := removeCapByReq caps closedCid
        memRecvNext caps' cache tree
      else
        FsServerStep.exit 0
    | FsServerEvent.okObj req readyCid =>
      match findCapByReq caps readyCid with
      | none => memRecvNext caps cache tree
      | some cap => memDispatchReq caps cache tree cap req
    | _ =>
      memRecvNext caps cache tree
  | MemFsState.afterReadFreeze caps cache tree respCid hpath offset want sz mtime =>
    match ev with
    | FsServerEvent.okReply frozenResp _ =>
      let entry : PageCacheEntry :=
        { hostPath := hpath
          offset   := offset
          reqLen   := want
          fileSize := sz
          mtime    := mtime
          resp     := frozenResp }
      let cache' := insertCache maxPageCache cache entry
      memReply caps cache' tree respCid frozenResp
    | FsServerEvent.err e =>
      memReply caps cache tree respCid (FsResp.err e)
    | _ =>
      memReply caps cache tree respCid (FsResp.err errNoMem)
  | MemFsState.afterMintReqCh caps cache tree cap relPath wantW =>
    match ev with
    | FsServerEvent.okWord subReq =>
      FsServerStep.openChanPeer cap.reqCid 1 fsRespHash 4
        (MemFsState.afterMintRespCh caps cache tree cap relPath wantW subReq)
    | _ =>
      memReply caps cache tree cap.respCid (FsResp.err errNoMem)
  | MemFsState.afterMintRespCh caps cache tree cap relPath wantW subReq =>
    match ev with
    | FsServerEvent.okWord subResp =>
      match mintAttenuatedCap caps cap relPath wantW subReq subResp with
      | Except.ok newCap =>
        let caps' := addCap caps newCap
        memReply caps' cache tree cap.respCid (FsResp.okSubdir subReq subResp)
      | Except.error e =>
        memReply caps cache tree cap.respCid (FsResp.err e)
    | _ =>
      memReply caps cache tree cap.respCid (FsResp.err errNoMem)
  | MemFsState.afterSend caps cache tree quitAfter =>
    if quitAfter then
      FsServerStep.exit 0
    else
      memRecvNext caps cache tree

/-- 100% pure-Ix read-only overlay MockFS SIP entrypoint (`initialMockTree`, `rootWritable = false`,
ZERO `IoCap`, ZERO Linux syscalls). -/
def runMockFsActor (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  runMemFsEngine initialMockTree false st ev

/-- 100% pure-Ix writable in-memory capability VFS SIP entrypoint (`emptyMemTree`,
`rootWritable = true`, ZERO `IoCap`, ZERO Linux syscalls). -/
def runMemFsActor (st : MemFsState) (ev : FsSrvEvent) : FsSrvStep MemFsState :=
  runMemFsEngine emptyMemTree true st ev

end IxOS.FsServer
