import IxOS.Blake3
import IxOS.ObjectStoreCodec
import IxOS.FsCore

/-!
# `IxOS.ObjectStore` — Pure-Ix §2.7 BLAKE3 `StoreCap` SIP & E2E Demo Actors

Implements three 100% pure-Ix actors compiled via `ix` -> `ixcc --ixos --replay-only` ->
`ixos-compile pack` (zero C, zero `NatLib`, zero `sorry`, zero `partial`, zero `unsafe`):

1. `runObjectStoreActor` (`ch0 = chanRecv StoreReq`, `ch1 = chanSend StoreResp`,
   `ch2 = chanSend FsReq`, `ch3 = chanRecv FsResp`):
   Content-addressed §2.7 BLAKE3 `StoreCap` & typed-object `PF_R` persistence SIP backed by
   an explicit attenuated `DirCap`. Wraps blobs in canonical pointer-free `IXOB` wire envelopes,
   hashes via pure-Ix BLAKE3-256 (`IxOS.Blake3.blake3Bytes`), writes atomically (CoW),
   maintains a bounded warm `PF_R` frozen-arena cache (`maxStoreCache`), and verifies both
   content integrity (`errCorrupt = 74`) and schema type address (`errTypeMismatch = 71`)
   fail-closed on every cold read.
2. `runStoreDemoClientActor` (`ch0 = fsReqCid`, `ch1 = fsRespCid`):
   9-stage end-to-end verification client that dynamically mints a `DirCap` and spawns
   `runObjectStoreActor` with zero C, exercises `putBlob`, warm `statBlob`, zero-copy `PF_R`
   slab pointer invariance across repeated `getBlob` hits, adversarial schema mismatch
   (`errTypeMismatch`), cache eviction + cold BLAKE3 verification, live on-disk 1-bit tampering
   detection (`errCorrupt`), and clean shutdown.
3. `runMemFsDemoClientActor` (`ch0 = rootReqCid`, `ch1 = rootRespCid`):
   End-to-end verification client for the zero-syscall pure-Ix `MemFs` SIP exercising writable
   VFS operations (`mkdir`, `writeAtomic`, `stat`, `rename`, `unlink`, sorted `readdir`),
   zero-copy `PF_R` page-cache pointer sharing across parent and attenuated read-only child
   `DirCap`s, 6/6 adversarial traversal/mutation/escalation/quit rejections (`errAcces`),
   and clean root shutdown.
-/

set_option autoImplicit false

namespace IxOS.ObjectStore

open IxOS.Fs IxOS.Abi IxOS.FsAbi IxOS.Blake3 IxOS.ObjectStoreCodec IxOS.FsCore

/-! ## 1. Executed BLAKE3 Envelope Verifier & Pure-`Init` Helpers -/

/-- Executed pure-Ix BLAKE3-256 `IXOB` envelope integrity and schema verifier. -/
def verifyEnvelope (expectedHash expectedType : Hash256) (raw : List UInt8) :
    Except UInt64 (List UInt8) :=
  verifyEnvelopeWith blake3Bytes expectedHash expectedType raw

/-- Flip bit 0 (`^^^ 1`) of the final byte in a byte list (tail-recursive, zero `NatLib`). -/
def flipLastByte (bs : List UInt8) : List UInt8 :=
  match revAcc [] bs with
  | [] => []
  | last :: restRev => revAcc [] ((last ^^^ 1) :: restRev)

/-! ## 2. Actor 1: Pure-Ix §2.7 BLAKE3 `StoreCap` & Typed-Object `PF_R` Persistence SIP -/

abbrev ObjStoreEvent := FsServerEvent StoreReq StoreResp FsResp
abbrev ObjStoreStep (S : Type) := FsServerStep S StoreResp FsReq

/-- Persistent channel bindings and warm `PF_R` typed-object cache for `runObjectStoreActor`. -/
structure ObjStoreCtx where
  storeReqCid  : UInt64
  storeRespCid : UInt64
  fsReqCid     : UInt64
  fsRespCid    : UInt64
  cache        : List StoreCacheEntry

/-- State machine for `runObjectStoreActor` (constructor 0 `init` is nullary so
`ctor0Word 0 = 1` matches `ixos_actor_entry`'s startup `state_word = 1ULL`). -/
inductive ObjStoreState where
  | init
  | afterBootInfo
  | afterCh2      (storeReqCid storeRespCid : UInt64)
  | afterCh3      (storeReqCid storeRespCid fsReqCid : UInt64)
  | waitReq       (ctx : ObjStoreCtx)
  | putWaitSendFs (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (payload : ByteArray)
                  (size : UInt64)
  | putWaitFsResp (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (payload : ByteArray)
                  (size : UInt64)
  | putWaitFreeze (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (size : UInt64)
  | getWaitSendFs (ctx : ObjStoreCtx) (blobHash expectedType : Hash256)
  | getWaitFsResp (ctx : ObjStoreCtx) (blobHash expectedType : Hash256)
  | getWaitFreeze (ctx : ObjStoreCtx) (blobHash expectedType : Hash256) (size : UInt64)
  | waitSendReply (ctx : ObjStoreCtx) (quitAfter : Bool) (quitCode : UInt64)

def storeReply (ctx : ObjStoreCtx) (resp : StoreResp) : ObjStoreStep ObjStoreState :=
  FsServerStep.sendChan ctx.storeRespCid storeRespHash resp
    (ObjStoreState.waitSendReply ctx false 0)

def handleObjStoreReq (ctx : ObjStoreCtx) (req : StoreReq) : ObjStoreStep ObjStoreState :=
  match req with
  | StoreReq.putBlob typeAddr payload =>
    let sz := byteArrayLenU64 payload
    if !Hash256.isWellBounded typeAddr || u64Lt maxBlobPayload sz then
      storeReply ctx (StoreResp.err errInval)
    else
      let envBytes := encodeEnvelopeBytes typeAddr (listOfByteArray payload)
      let blobHash := blake3Bytes envBytes
      let fname := blobFileName blobHash
      FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash
        (DirCap.writeAtomicReq fname (byteArrayOfList envBytes))
        (ObjStoreState.putWaitSendFs ctx blobHash typeAddr payload sz)
  | StoreReq.getBlob blobHash expectedType =>
    match lookupStoreCache ctx.cache blobHash expectedType with
    | some frozenResp =>
      storeReply ctx frozenResp
    | none =>
      let fname := blobFileName blobHash
      FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash
        (DirCap.readReq fname 0 maxChunkBytes)
        (ObjStoreState.getWaitSendFs ctx blobHash expectedType)
  | StoreReq.statBlob blobHash =>
    match lookupStoreCacheAnyType ctx.cache blobHash with
    | some (_, sz) => storeReply ctx (StoreResp.okStat 1 sz)
    | none => storeReply ctx (StoreResp.okStat 0 0)
  | StoreReq.evictCache _ =>
    let ctx' : ObjStoreCtx := { ctx with cache := evictStoreCache ctx.cache }
    storeReply ctx' (StoreResp.okUnit 0)
  | StoreReq.quit code =>
    FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.okUnit code)
      (ObjStoreState.waitSendReply ctx true code)

/-- 100% pure-Ix §2.7 BLAKE3 `StoreCap` & Typed-Object `PF_R` Persistence SIP actor.
Channels (passed via `spawnTyped`):
- `ch0`: `chanRecv StoreReq`
- `ch1`: `chanSend StoreResp`
- `ch2`: `chanSend FsReq` (backing `DirCap` request endpoint)
- `ch3`: `chanRecv FsResp` (backing `DirCap` response endpoint) -/
def runObjectStoreActor (st : ObjStoreState) (ev : ObjStoreEvent) : ObjStoreStep ObjStoreState :=
  match st with
  | ObjStoreState.init =>
    FsServerStep.getBootInfo ObjStoreState.afterBootInfo
  | ObjStoreState.afterBootInfo =>
    match ev with
    | FsServerEvent.okWord w =>
      let storeReqCid := (w >>> 32) &&& 0xFFFF
      let storeRespCid := (w >>> 16) &&& 0xFFFF
      FsServerStep.getChanId 2 (ObjStoreState.afterCh2 storeReqCid storeRespCid)
    | _ => FsServerStep.exit 1
  | ObjStoreState.afterCh2 storeReqCid storeRespCid =>
    match ev with
    | FsServerEvent.okWord fsReqCid =>
      FsServerStep.getChanId 3 (ObjStoreState.afterCh3 storeReqCid storeRespCid fsReqCid)
    | _ => FsServerStep.exit 2
  | ObjStoreState.afterCh3 storeReqCid storeRespCid fsReqCid =>
    match ev with
    | FsServerEvent.okWord fsRespCid =>
      let ctx : ObjStoreCtx :=
        { storeReqCid := storeReqCid
          storeRespCid := storeRespCid
          fsReqCid := fsReqCid
          fsRespCid := fsRespCid
          cache := [] }
      FsServerStep.recvChan storeReqCid storeReqHash 2 (ObjStoreState.waitReq ctx)
    | _ => FsServerStep.exit 3
  | ObjStoreState.waitReq ctx =>
    match ev with
    | FsServerEvent.okObj req _ => handleObjStoreReq ctx req
    | _ => FsServerStep.exit 0
  | ObjStoreState.putWaitSendFs ctx blobHash typeAddr payload sz =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan ctx.fsRespCid fsRespHash 7
        (ObjStoreState.putWaitFsResp ctx blobHash typeAddr payload sz)
    | _ => storeReply ctx (StoreResp.err errInval)
  | ObjStoreState.putWaitFsResp ctx blobHash typeAddr payload sz =>
    match ev with
    | FsServerEvent.okAux (FsResp.okWrite written) _ =>
      if !u64Eq written (envelopeHeaderBytes + sz) then
        storeReply ctx (StoreResp.err errInval)
      else
        FsServerStep.freezeVal storeRespHash (StoreResp.okBlob blobHash typeAddr payload)
          (ObjStoreState.putWaitFreeze ctx blobHash typeAddr sz)
    | FsServerEvent.okAux (FsResp.err e) _ =>
      storeReply ctx (StoreResp.err e)
    | _ => storeReply ctx (StoreResp.err errInval)
  | ObjStoreState.putWaitFreeze ctx blobHash typeAddr sz =>
    match ev with
    | FsServerEvent.okReply frozenBlob _ =>
      let entry : StoreCacheEntry :=
        { blobHash := blobHash, typeAddr := typeAddr, size := sz, resp := frozenBlob }
      let ctx' : ObjStoreCtx :=
        { ctx with cache := insertStoreCache maxStoreCache ctx.cache entry }
      storeReply ctx' (StoreResp.okPut blobHash sz)
    | _ =>
      storeReply ctx (StoreResp.okPut blobHash sz)
  | ObjStoreState.getWaitSendFs ctx blobHash expectedType =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan ctx.fsRespCid fsRespHash 7
        (ObjStoreState.getWaitFsResp ctx blobHash expectedType)
    | _ => storeReply ctx (StoreResp.err errInval)
  | ObjStoreState.getWaitFsResp ctx blobHash expectedType =>
    match ev with
    | FsServerEvent.okAux (FsResp.okBytes totalSize _ rawBA) _ =>
      let rawBytes := listOfByteArray rawBA
      if !u64Eq totalSize (listLenU64 rawBytes) then
        storeReply ctx (StoreResp.err errCorrupt)
      else
        match verifyEnvelope blobHash expectedType rawBytes with
        | Except.error e =>
          storeReply ctx (StoreResp.err e)
        | Except.ok payloadBytes =>
          let sz := listLenU64 payloadBytes
          let payloadBA := byteArrayOfList payloadBytes
          FsServerStep.freezeVal storeRespHash (StoreResp.okBlob blobHash expectedType payloadBA)
            (ObjStoreState.getWaitFreeze ctx blobHash expectedType sz)
    | FsServerEvent.okAux (FsResp.err e) _ =>
      storeReply ctx (StoreResp.err e)
    | _ => storeReply ctx (StoreResp.err errInval)
  | ObjStoreState.getWaitFreeze ctx blobHash expectedType sz =>
    match ev with
    | FsServerEvent.okReply frozenBlob _ =>
      let entry : StoreCacheEntry :=
        { blobHash := blobHash, typeAddr := expectedType, size := sz, resp := frozenBlob }
      let ctx' : ObjStoreCtx :=
        { ctx with cache := insertStoreCache maxStoreCache ctx.cache entry }
      storeReply ctx' frozenBlob
    | FsServerEvent.err e =>
      storeReply ctx (StoreResp.err e)
    | _ => storeReply ctx (StoreResp.err errNoMem)
  | ObjStoreState.waitSendReply ctx quitAfter quitCode =>
    if quitAfter then
      FsServerStep.exit quitCode
    else
      match ev with
      | FsServerEvent.okWord _ =>
        FsServerStep.recvChan ctx.storeReqCid storeReqHash 2 (ObjStoreState.waitReq ctx)
      | _ => FsServerStep.exit 0

/-! ## 3. Actor 2: Pure-Ix `StoreCap` E2E Demo Client (`runStoreDemoClientActor`) -/

abbrev StoreClientEvent := FsServerEvent StoreResp StoreResp FsResp
abbrev StoreClientStep (S : Type) := FsServerStep S StoreReq FsReq

/-- Demo schema type address A for `runStoreDemoClientActor`. -/
def demoTypeA : Hash256 :=
  Hash256.mk8 0x11112222 0x33334444 0x55556666 0x77778888
              0x9999aaaa 0xbbbbcccc 0xddddeeee 0xffff0001

/-- Demo schema type address B (mismatch control) for `runStoreDemoClientActor`. -/
def demoTypeB : Hash256 :=
  Hash256.mk8 0x11112222 0x33334444 0x55556666 0x77778888
              0x9999aaaa 0xbbbbcccc 0xddddeeee 0xffff0002

/-- Canonical 24-byte test payload persisted and verified by `runStoreDemoClientActor`. -/
def demoPayloadStr : String := "Certified typed blob v1!"

/-- Channel handles and observed blob metadata carried across `runStoreDemoClientActor` stages. -/
structure StoreClientCtx where
  fsReqCid     : UInt64
  fsRespCid    : UInt64
  storeReqCid  : UInt64
  storeRespCid : UInt64
  blobHash     : Hash256
  warmPtr1     : UInt64

/-- Logical RPC phase against the dynamically spawned `ObjectStore` SIP. -/
inductive StoreRpcPhase where
  | s1Put
  | s2StatWarm
  | s3GetWarm1
  | s4GetWarm2
  | s5GetBadType
  | s6Evict
  | s6StatCold
  | s7GetCold
  | s8Evict
  | s8GetCorrupt
  | s9StoreQuit

/-- Logical RPC phase against the backing Host-Mount Linux FS SIP. -/
inductive StoreFsPhase where
  | s8ReadRaw
  | s8WriteCorrupt
  | s9FsQuit

/-- Continuation tag executed immediately after an `actor-log` emission. -/
inductive StoreLogNext where
  | after801
  | after802
  | after803
  | after804
  | after805
  | after800

/-- State machine for `runStoreDemoClientActor` (constructor 0 `init` is nullary). -/
inductive StoreClientState where
  | init
  | s0BootInfo
  | s0WaitMintSend (fsReqCid fsRespCid : UInt64)
  | s0WaitMintResp (fsReqCid fsRespCid : UInt64)
  | s0WaitOpenReq  (fsReqCid fsRespCid subFsReq subFsResp : UInt64)
  | s0WaitOpenResp (fsReqCid fsRespCid subFsReq subFsResp storeReqCid : UInt64)
  | s0WaitSpawn    (ctx : StoreClientCtx)
  | waitStoreSend  (ctx : StoreClientCtx) (phase : StoreRpcPhase)
  | waitStoreResp  (ctx : StoreClientCtx) (phase : StoreRpcPhase)
  | waitFsSend     (ctx : StoreClientCtx) (phase : StoreFsPhase)
  | waitFsResp     (ctx : StoreClientCtx) (phase : StoreFsPhase)
  | afterLog       (ctx : StoreClientCtx) (next : StoreLogNext)
  | fail           (code : UInt64)

private def storeFail (stepCode detail : UInt64) : StoreClientStep StoreClientState :=
  FsServerStep.log 899 stepCode detail (StoreClientState.fail stepCode)

private def storeRpcPhaseCode : StoreRpcPhase → UInt64
  | StoreRpcPhase.s1Put        => 1
  | StoreRpcPhase.s2StatWarm   => 2
  | StoreRpcPhase.s3GetWarm1   => 3
  | StoreRpcPhase.s4GetWarm2   => 4
  | StoreRpcPhase.s5GetBadType => 5
  | StoreRpcPhase.s6Evict      => 6
  | StoreRpcPhase.s6StatCold   => 7
  | StoreRpcPhase.s7GetCold    => 8
  | StoreRpcPhase.s8Evict      => 9
  | StoreRpcPhase.s8GetCorrupt => 10
  | StoreRpcPhase.s9StoreQuit  => 11

private def storeFsPhaseCode : StoreFsPhase → UInt64
  | StoreFsPhase.s8ReadRaw      => 1
  | StoreFsPhase.s8WriteCorrupt => 2
  | StoreFsPhase.s9FsQuit       => 3

private def storeRpc (ctx : StoreClientCtx) (req : StoreReq) (phase : StoreRpcPhase) :
    StoreClientStep StoreClientState :=
  FsServerStep.sendChan ctx.storeReqCid storeReqHash req
    (StoreClientState.waitStoreSend ctx phase)

private def storeFsRpc (ctx : StoreClientCtx) (req : FsReq) (phase : StoreFsPhase) :
    StoreClientStep StoreClientState :=
  FsServerStep.sendAuxChan ctx.fsReqCid fsReqHash req
    (StoreClientState.waitFsSend ctx phase)

private def handleStoreClientResp (ctx : StoreClientCtx) (phase : StoreRpcPhase)
    (resp : StoreResp) (ptr : UInt64) : StoreClientStep StoreClientState :=
  match phase with
  | StoreRpcPhase.s1Put =>
    match resp with
    | StoreResp.okPut blobHash sz =>
      if u64Eq sz 24 then
        let ctx' := { ctx with blobHash := blobHash }
        FsServerStep.log 801 24 (blobHash.h0 &&& 0xFFFFFFFF)
          (StoreClientState.afterLog ctx' StoreLogNext.after801)
      else
        storeFail 11 sz
    | StoreResp.err e => storeFail 12 e
    | _ => storeFail 13 0
  | StoreRpcPhase.s2StatWarm =>
    match resp with
    | StoreResp.okStat cached sz =>
      if u64Eq cached 1 && u64Eq sz 24 then
        storeRpc ctx (StoreReq.getBlob ctx.blobHash demoTypeA) StoreRpcPhase.s3GetWarm1
      else
        storeFail 21 ((cached <<< 16) ||| sz)
    | StoreResp.err e => storeFail 22 e
    | _ => storeFail 23 0
  | StoreRpcPhase.s3GetWarm1 =>
    match resp with
    | StoreResp.okBlob bh ta payload =>
      if Hash256.eq bh ctx.blobHash &&
         Hash256.eq ta demoTypeA &&
         bytesEq (listOfByteArray payload) (bytesOfStr demoPayloadStr) &&
         !u64Eq ptr 0 then
        let ctx' := { ctx with warmPtr1 := ptr }
        storeRpc ctx' (StoreReq.getBlob ctx'.blobHash demoTypeA) StoreRpcPhase.s4GetWarm2
      else
        storeFail 31 (byteArrayLenU64 payload)
    | StoreResp.err e => storeFail 32 e
    | _ => storeFail 33 0
  | StoreRpcPhase.s4GetWarm2 =>
    match resp with
    | StoreResp.okBlob bh ta payload =>
      if Hash256.eq bh ctx.blobHash &&
         Hash256.eq ta demoTypeA &&
         bytesEq (listOfByteArray payload) (bytesOfStr demoPayloadStr) &&
         u64Eq ctx.warmPtr1 ptr then
        FsServerStep.log 802 1 24 (StoreClientState.afterLog ctx StoreLogNext.after802)
      else
        storeFail 41 (if u64Eq ctx.warmPtr1 ptr then 1 else 2)
    | StoreResp.err e => storeFail 42 e
    | _ => storeFail 43 0
  | StoreRpcPhase.s5GetBadType =>
    match resp with
    | StoreResp.err e =>
      if u64Eq e errTypeMismatch then
        FsServerStep.log 803 errTypeMismatch 0
          (StoreClientState.afterLog ctx StoreLogNext.after803)
      else
        storeFail 51 e
    | _ => storeFail 52 0
  | StoreRpcPhase.s6Evict =>
    match resp with
    | StoreResp.okUnit _ =>
      storeRpc ctx (StoreReq.statBlob ctx.blobHash) StoreRpcPhase.s6StatCold
    | StoreResp.err e => storeFail 61 e
    | _ => storeFail 62 0
  | StoreRpcPhase.s6StatCold =>
    match resp with
    | StoreResp.okStat cached sz =>
      if u64Eq cached 0 && u64Eq sz 0 then
        storeRpc ctx (StoreReq.getBlob ctx.blobHash demoTypeA) StoreRpcPhase.s7GetCold
      else
        storeFail 64 ((cached <<< 16) ||| sz)
    | StoreResp.err e => storeFail 65 e
    | _ => storeFail 66 0
  | StoreRpcPhase.s7GetCold =>
    match resp with
    | StoreResp.okBlob bh ta payload =>
      if Hash256.eq bh ctx.blobHash &&
         Hash256.eq ta demoTypeA &&
         bytesEq (listOfByteArray payload) (bytesOfStr demoPayloadStr) then
        FsServerStep.log 804 1 24 (StoreClientState.afterLog ctx StoreLogNext.after804)
      else
        storeFail 71 (byteArrayLenU64 payload)
    | StoreResp.err e => storeFail 72 e
    | _ => storeFail 73 0
  | StoreRpcPhase.s8Evict =>
    match resp with
    | StoreResp.okUnit _ =>
      storeRpc ctx (StoreReq.getBlob ctx.blobHash demoTypeA) StoreRpcPhase.s8GetCorrupt
    | StoreResp.err e => storeFail 85 e
    | _ => storeFail 86 0
  | StoreRpcPhase.s8GetCorrupt =>
    match resp with
    | StoreResp.err e =>
      if u64Eq e errCorrupt then
        FsServerStep.log 805 errCorrupt 0
          (StoreClientState.afterLog ctx StoreLogNext.after805)
      else
        storeFail 87 e
    | _ => storeFail 88 0
  | StoreRpcPhase.s9StoreQuit =>
    match resp with
    | StoreResp.okUnit _ =>
      storeFsRpc ctx (FsReq.quit 0) StoreFsPhase.s9FsQuit
    | StoreResp.err e => storeFail 91 e
    | _ => storeFail 92 0

private def handleStoreFsResp (ctx : StoreClientCtx) (phase : StoreFsPhase) (resp : FsResp) :
    StoreClientStep StoreClientState :=
  match phase with
  | StoreFsPhase.s8ReadRaw =>
    match resp with
    | FsResp.okBytes _ _ rawBA =>
      let rawList := listOfByteArray rawBA
      match rawList with
      | [] => storeFail 81 0
      | _ :: _ =>
        let corruptedBA := byteArrayOfList (flipLastByte rawList)
        storeFsRpc ctx (DirCap.writeAtomicReq (blobFileName ctx.blobHash) corruptedBA)
          StoreFsPhase.s8WriteCorrupt
    | FsResp.err e => storeFail 82 e
    | _ => storeFail 83 0
  | StoreFsPhase.s8WriteCorrupt =>
    match resp with
    | FsResp.okWrite _ =>
      storeRpc ctx (StoreReq.evictCache 0) StoreRpcPhase.s8Evict
    | FsResp.err e => storeFail 84 e
    | _ => storeFail 89 0
  | StoreFsPhase.s9FsQuit =>
    match resp with
    | FsResp.okUnit _ =>
      FsServerStep.log 800 1 5 (StoreClientState.afterLog ctx StoreLogNext.after800)
    | FsResp.err e => storeFail 93 e
    | _ => storeFail 94 0

/-- 100% pure-Ix `StoreCap` E2E Demo Client (`ch0 = fsReqCid`, `ch1 = fsRespCid`).
Bootstraps `runObjectStoreActor` dynamically via `mintSubdir` + `openChan` + `spawnTyped`,
then verifies put, warm `PF_R` zero-copy pointer sharing, schema mismatch (`71`), cache
eviction + cold BLAKE3 verification, live 1-bit disk corruption detection (`74`), and
clean shutdown. -/
def runStoreDemoClientActor (st : StoreClientState) (ev : StoreClientEvent) :
    StoreClientStep StoreClientState :=
  match st with
  | StoreClientState.init =>
    FsServerStep.getBootInfo StoreClientState.s0BootInfo
  | StoreClientState.s0BootInfo =>
    match ev with
    | FsServerEvent.okWord w =>
      let fsReqCid := (w >>> 32) &&& 0xFFFF
      let fsRespCid := (w >>> 16) &&& 0xFFFF
      FsServerStep.sendAuxChan fsReqCid fsReqHash (DirCap.mintSubdirReq "." true)
        (StoreClientState.s0WaitMintSend fsReqCid fsRespCid)
    | _ => storeFail 1 0
  | StoreClientState.s0WaitMintSend fsReqCid fsRespCid =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan fsRespCid fsRespHash 7
        (StoreClientState.s0WaitMintResp fsReqCid fsRespCid)
    | _ => storeFail 2 0
  | StoreClientState.s0WaitMintResp fsReqCid fsRespCid =>
    match ev with
    | FsServerEvent.okAux (FsResp.okSubdir subFsReq subFsResp) _ =>
      FsServerStep.openChan storeReqHash 4
        (StoreClientState.s0WaitOpenReq fsReqCid fsRespCid subFsReq subFsResp)
    | FsServerEvent.okAux (FsResp.err e) _ => storeFail 3 e
    | _ => storeFail 4 0
  | StoreClientState.s0WaitOpenReq fsReqCid fsRespCid subFsReq subFsResp =>
    match ev with
    | FsServerEvent.okWord storeReqCid =>
      FsServerStep.openChan storeRespHash 4
        (StoreClientState.s0WaitOpenResp fsReqCid fsRespCid subFsReq subFsResp storeReqCid)
    | _ => storeFail 5 0
  | StoreClientState.s0WaitOpenResp fsReqCid fsRespCid subFsReq subFsResp storeReqCid =>
    match ev with
    | FsServerEvent.okWord storeRespCid =>
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanRecv storeReqCid storeReqHash,
          DynSpawnArg.chanSend storeRespCid storeRespHash,
          DynSpawnArg.chanSend subFsReq fsReqHash,
          DynSpawnArg.chanRecv subFsResp fsRespHash ]
      let ctx : StoreClientCtx :=
        { fsReqCid := fsReqCid
          fsRespCid := fsRespCid
          storeReqCid := storeReqCid
          storeRespCid := storeRespCid
          blobHash := demoTypeA
          warmPtr1 := 0 }
      FsServerStep.spawnTyped objectStoreAddr args (StoreClientState.s0WaitSpawn ctx)
    | _ => storeFail 6 0
  | StoreClientState.s0WaitSpawn ctx =>
    match ev with
    | FsServerEvent.okWord _ =>
      storeRpc ctx (StoreReq.putBlob demoTypeA demoPayloadStr.toByteArray) StoreRpcPhase.s1Put
    | _ => storeFail 7 0
  | StoreClientState.waitStoreSend ctx phase =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan ctx.storeRespCid storeRespHash 4
        (StoreClientState.waitStoreResp ctx phase)
    | _ => storeFail 8 (storeRpcPhaseCode phase)
  | StoreClientState.waitStoreResp ctx phase =>
    match ev with
    | FsServerEvent.okReply resp ptr => handleStoreClientResp ctx phase resp ptr
    | _ => storeFail 9 (storeRpcPhaseCode phase)
  | StoreClientState.waitFsSend ctx phase =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan ctx.fsRespCid fsRespHash 7
        (StoreClientState.waitFsResp ctx phase)
    | _ => storeFail 18 (storeFsPhaseCode phase)
  | StoreClientState.waitFsResp ctx phase =>
    match ev with
    | FsServerEvent.okAux resp _ => handleStoreFsResp ctx phase resp
    | _ => storeFail 19 (storeFsPhaseCode phase)
  | StoreClientState.afterLog ctx next =>
    match next with
    | StoreLogNext.after801 =>
      storeRpc ctx (StoreReq.statBlob ctx.blobHash) StoreRpcPhase.s2StatWarm
    | StoreLogNext.after802 =>
      storeRpc ctx (StoreReq.getBlob ctx.blobHash demoTypeB) StoreRpcPhase.s5GetBadType
    | StoreLogNext.after803 =>
      storeRpc ctx (StoreReq.evictCache 0) StoreRpcPhase.s6Evict
    | StoreLogNext.after804 =>
      storeFsRpc ctx (DirCap.readReq (blobFileName ctx.blobHash) 0 maxChunkBytes)
        StoreFsPhase.s8ReadRaw
    | StoreLogNext.after805 =>
      storeRpc ctx (StoreReq.quit 0) StoreRpcPhase.s9StoreQuit
    | StoreLogNext.after800 =>
      FsServerStep.exit 0
  | StoreClientState.fail code =>
    FsServerStep.exit code

/-! ## 4. Actor 3: Pure-Ix `MemFs` E2E Demo Client (`runMemFsDemoClientActor`) -/

abbrev MemClientEvent := FsServerEvent FsResp FsResp FsResp
abbrev MemClientStep (S : Type) := FsServerStep S FsReq FsReq

/-- Canonical 28-byte payload written and shared via `PF_R` page cache in `MemFs`. -/
def memHelloStr : String := "Pure SIP MemFS zero-syscall!"

/-- Channel handles and observed `PF_R` slab pointer carried by `runMemFsDemoClientActor`. -/
structure MemClientCtx where
  rootReqCid  : UInt64
  rootRespCid : UInt64
  subReqCid   : UInt64
  subRespCid  : UInt64
  ptr1        : UInt64

/-- Logical RPC phase for `runMemFsDemoClientActor`. -/
inductive MemPhase where
  | pMkdirAlice
  | pMkdirSrc
  | pWriteHello
  | pWriteSecret
  | pStatHello
  | pWriteTmp
  | pRenameTmp
  | pUnlinkKept
  | pReaddirSrc
  | pRead1
  | pRead2
  | pMintSub
  | pSubRead
  | pAdvTraversal
  | pAdvWrite
  | pAdvMkdir
  | pAdvUnlink
  | pAdvEscalate
  | pAdvQuit
  | pRootQuit

/-- Continuation tag executed immediately after an `actor-log` emission in `MemFs` demo. -/
inductive MemLogNext where
  | after701
  | after702
  | after703

/-- State machine for `runMemFsDemoClientActor` (constructor 0 `init` is nullary). -/
inductive MemClientState where
  | init
  | afterBootInfo
  | waitSend (ctx : MemClientCtx) (respCid : UInt64) (phase : MemPhase)
  | waitResp (ctx : MemClientCtx) (phase : MemPhase)
  | afterLog (ctx : MemClientCtx) (next : MemLogNext)
  | fail     (code : UInt64)

private def memFail (stepCode detail : UInt64) : MemClientStep MemClientState :=
  FsServerStep.log 799 stepCode detail (MemClientState.fail stepCode)

private def memPhaseCode : MemPhase → UInt64
  | MemPhase.pMkdirAlice   => 1
  | MemPhase.pMkdirSrc     => 2
  | MemPhase.pWriteHello   => 3
  | MemPhase.pWriteSecret  => 4
  | MemPhase.pStatHello    => 5
  | MemPhase.pWriteTmp     => 6
  | MemPhase.pRenameTmp    => 7
  | MemPhase.pUnlinkKept   => 8
  | MemPhase.pReaddirSrc   => 9
  | MemPhase.pRead1        => 10
  | MemPhase.pRead2        => 11
  | MemPhase.pMintSub      => 12
  | MemPhase.pSubRead      => 13
  | MemPhase.pAdvTraversal => 14
  | MemPhase.pAdvWrite     => 15
  | MemPhase.pAdvMkdir     => 16
  | MemPhase.pAdvUnlink    => 17
  | MemPhase.pAdvEscalate  => 18
  | MemPhase.pAdvQuit      => 19
  | MemPhase.pRootQuit     => 20

private def memRpc (ctx : MemClientCtx) (useSub : Bool) (req : FsReq) (phase : MemPhase) :
    MemClientStep MemClientState :=
  let reqCid := if useSub then ctx.subReqCid else ctx.rootReqCid
  let respCid := if useSub then ctx.subRespCid else ctx.rootRespCid
  FsServerStep.sendChan reqCid fsReqHash req (MemClientState.waitSend ctx respCid phase)

private def handleMemResp (ctx : MemClientCtx) (phase : MemPhase) (resp : FsResp)
    (ptr : UInt64) : MemClientStep MemClientState :=
  match phase with
  | MemPhase.pMkdirAlice =>
    match resp with
    | FsResp.okUnit _ =>
      memRpc ctx false (DirCap.mkdirReq "alice/src") MemPhase.pMkdirSrc
    | FsResp.err e => memFail 11 e
    | _ => memFail 12 0
  | MemPhase.pMkdirSrc =>
    match resp with
    | FsResp.okUnit _ =>
      memRpc ctx false (DirCap.writeAtomicReq "alice/src/hello.txt" memHelloStr.toByteArray)
        MemPhase.pWriteHello
    | FsResp.err e => memFail 13 e
    | _ => memFail 14 0
  | MemPhase.pWriteHello =>
    match resp with
    | FsResp.okWrite n =>
      if u64Eq n 28 then
        memRpc ctx false (DirCap.writeAtomicReq "alice/secret.txt" "TOP_SECRET".toByteArray)
          MemPhase.pWriteSecret
      else
        memFail 15 n
    | FsResp.err e => memFail 16 e
    | _ => memFail 17 0
  | MemPhase.pWriteSecret =>
    match resp with
    | FsResp.okWrite n =>
      if u64Eq n 10 then
        memRpc ctx false (DirCap.statReq "alice/src/hello.txt") MemPhase.pStatHello
      else
        memFail 18 n
    | FsResp.err e => memFail 19 e
    | _ => memFail 20 0
  | MemPhase.pStatHello =>
    match resp with
    | FsResp.okStat kind sz _ =>
      if u64Eq kind kindFile && u64Eq sz 28 then
        memRpc ctx false (DirCap.writeAtomicReq "alice/src/tmp.txt" "scratch".toByteArray)
          MemPhase.pWriteTmp
      else
        memFail 21 ((kind <<< 16) ||| sz)
    | FsResp.err e => memFail 22 e
    | _ => memFail 23 0
  | MemPhase.pWriteTmp =>
    match resp with
    | FsResp.okWrite n =>
      if u64Eq n 7 then
        memRpc ctx false (DirCap.renameReq "alice/src/tmp.txt" "alice/src/kept.txt")
          MemPhase.pRenameTmp
      else
        memFail 31 n
    | FsResp.err e => memFail 32 e
    | _ => memFail 33 0
  | MemPhase.pRenameTmp =>
    match resp with
    | FsResp.okUnit _ =>
      memRpc ctx false (DirCap.unlinkFileReq "alice/src/kept.txt") MemPhase.pUnlinkKept
    | FsResp.err e => memFail 34 e
    | _ => memFail 35 0
  | MemPhase.pUnlinkKept =>
    match resp with
    | FsResp.okUnit _ =>
      memRpc ctx false (DirCap.readdirReq "alice/src") MemPhase.pReaddirSrc
    | FsResp.err e => memFail 36 e
    | _ => memFail 37 0
  | MemPhase.pReaddirSrc =>
    match resp with
    | FsResp.okBytes _ _ data =>
      if bytesEq (listOfByteArray data) (bytesOfStr "F 28 hello.txt\n") then
        memRpc ctx false (DirCap.readReq "alice/src/hello.txt" 0 maxChunkBytes) MemPhase.pRead1
      else
        memFail 38 (byteArrayLenU64 data)
    | FsResp.err e => memFail 39 e
    | _ => memFail 40 0
  | MemPhase.pRead1 =>
    match resp with
    | FsResp.okBytes _ _ data =>
      if bytesEq (listOfByteArray data) (bytesOfStr memHelloStr) && !u64Eq ptr 0 then
        let ctx' := { ctx with ptr1 := ptr }
        memRpc ctx' false (DirCap.readReq "alice/src/hello.txt" 0 maxChunkBytes) MemPhase.pRead2
      else
        memFail 41 (byteArrayLenU64 data)
    | FsResp.err e => memFail 42 e
    | _ => memFail 43 0
  | MemPhase.pRead2 =>
    match resp with
    | FsResp.okBytes _ _ data =>
      if bytesEq (listOfByteArray data) (bytesOfStr memHelloStr) && u64Eq ctx.ptr1 ptr then
        FsServerStep.log 701 28 1 (MemClientState.afterLog ctx MemLogNext.after701)
      else
        memFail 44 (if u64Eq ctx.ptr1 ptr then 1 else 2)
    | FsResp.err e => memFail 45 e
    | _ => memFail 46 0
  | MemPhase.pMintSub =>
    match resp with
    | FsResp.okSubdir subReq subResp =>
      let ctx' := { ctx with subReqCid := subReq, subRespCid := subResp }
      memRpc ctx' true (DirCap.readReq "hello.txt" 0 maxChunkBytes) MemPhase.pSubRead
    | FsResp.err e => memFail 51 e
    | _ => memFail 52 0
  | MemPhase.pSubRead =>
    match resp with
    | FsResp.okBytes _ _ data =>
      if bytesEq (listOfByteArray data) (bytesOfStr memHelloStr) && u64Eq ctx.ptr1 ptr then
        FsServerStep.log 702 1 28 (MemClientState.afterLog ctx MemLogNext.after702)
      else
        memFail 53 (if u64Eq ctx.ptr1 ptr then 1 else 2)
    | FsResp.err e => memFail 54 e
    | _ => memFail 55 0
  | MemPhase.pAdvTraversal =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        memRpc ctx true (DirCap.writeAtomicReq "pwn.txt" "x".toByteArray) MemPhase.pAdvWrite
      else
        memFail 61 e
    | _ => memFail 62 0
  | MemPhase.pAdvWrite =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        memRpc ctx true (DirCap.mkdirReq "bad") MemPhase.pAdvMkdir
      else
        memFail 63 e
    | _ => memFail 64 0
  | MemPhase.pAdvMkdir =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        memRpc ctx true (DirCap.unlinkFileReq "hello.txt") MemPhase.pAdvUnlink
      else
        memFail 65 e
    | _ => memFail 66 0
  | MemPhase.pAdvUnlink =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        memRpc ctx true (DirCap.mintSubdirReq "." true) MemPhase.pAdvEscalate
      else
        memFail 67 e
    | _ => memFail 68 0
  | MemPhase.pAdvEscalate =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        memRpc ctx true (FsReq.quit 0) MemPhase.pAdvQuit
      else
        memFail 69 e
    | _ => memFail 70 0
  | MemPhase.pAdvQuit =>
    match resp with
    | FsResp.err e =>
      if u64Eq e errAcces then
        FsServerStep.log 703 6 0 (MemClientState.afterLog ctx MemLogNext.after703)
      else
        memFail 71 e
    | _ => memFail 72 0
  | MemPhase.pRootQuit =>
    match resp with
    | FsResp.okUnit _ => FsServerStep.exit 0
    | FsResp.err e => memFail 73 e
    | _ => memFail 74 0

/-- 100% pure-Ix `MemFs` E2E Demo Client (`ch0 = rootReqCid`, `ch1 = rootRespCid`).
Exercises the pure-Ix writable in-memory VFS (`runMemFsActor`) end-to-end with zero Linux
syscalls: directory & file CRUD, deterministic sorted `readdir`, zero-copy `PF_R` page-cache
sharing across parent & attenuated read-only `DirCap`, 6/6 adversarial attack rejections,
and clean root shutdown. -/
def runMemFsDemoClientActor (st : MemClientState) (ev : MemClientEvent) :
    MemClientStep MemClientState :=
  match st with
  | MemClientState.init =>
    FsServerStep.getBootInfo MemClientState.afterBootInfo
  | MemClientState.afterBootInfo =>
    match ev with
    | FsServerEvent.okWord w =>
      let rootReqCid := (w >>> 32) &&& 0xFFFF
      let rootRespCid := (w >>> 16) &&& 0xFFFF
      let ctx : MemClientCtx :=
        { rootReqCid := rootReqCid
          rootRespCid := rootRespCid
          subReqCid := 0
          subRespCid := 0
          ptr1 := 0 }
      memRpc ctx false (DirCap.mkdirReq "alice") MemPhase.pMkdirAlice
    | _ => memFail 1 0
  | MemClientState.waitSend ctx respCid phase =>
    match ev with
    | FsServerEvent.okWord _ =>
      FsServerStep.recvChan respCid fsRespHash 4 (MemClientState.waitResp ctx phase)
    | _ => memFail 2 (memPhaseCode phase)
  | MemClientState.waitResp ctx phase =>
    match ev with
    | FsServerEvent.okReply resp ptr => handleMemResp ctx phase resp ptr
    | _ => memFail 3 (memPhaseCode phase)
  | MemClientState.afterLog ctx next =>
    match next with
    | MemLogNext.after701 =>
      memRpc ctx false (DirCap.mintSubdirReq "alice/src" false) MemPhase.pMintSub
    | MemLogNext.after702 =>
      memRpc ctx true (DirCap.readReq "../secret.txt" 0 maxChunkBytes) MemPhase.pAdvTraversal
    | MemLogNext.after703 =>
      memRpc ctx false (FsReq.quit 0) MemPhase.pRootQuit
  | MemClientState.fail code =>
    FsServerStep.exit code

/-! ## 5. Executed `verifyEnvelope` Soundness Corollaries -/

/-- Honest acceptance corollary for the executed BLAKE3 verifier `verifyEnvelope`. -/
theorem verifyEnvelope_accepts_honest (ta : Hash256) (payload : List UInt8)
    (hta : Hash256.WellBounded ta) (hlen : payload.length ≤ maxBlobPayload.toNat) :
    let raw := encodeEnvelopeBytes ta payload
    verifyEnvelope (blake3Bytes raw) ta raw = Except.ok payload :=
  verifyEnvelopeWith_accepts_honest blake3Bytes ta payload hta hlen

/-- Integrity rejection corollary: any BLAKE3 digest mismatch yields `errCorrupt` (`74`). -/
theorem verifyEnvelope_rejects_bad_hash (expectedHash expectedType : Hash256) (raw : List UInt8)
    (hbad : blake3Bytes raw ≠ expectedHash) :
    verifyEnvelope expectedHash expectedType raw = Except.error errCorrupt :=
  verifyEnvelopeWith_rejects_bad_hash blake3Bytes expectedHash expectedType raw hbad

/-- Schema rejection corollary: any `typeAddr` mismatch yields `errTypeMismatch` (`71`). -/
theorem verifyEnvelope_rejects_bad_type (expectedHash expectedType : Hash256) (raw : List UInt8)
    (env : BlobEnvelope) (hhash : blake3Bytes raw = expectedHash)
    (hdec : decodeEnvelopeBytes raw = some env) (hbadType : env.typeAddr ≠ expectedType) :
    verifyEnvelope expectedHash expectedType raw = Except.error errTypeMismatch :=
  verifyEnvelopeWith_rejects_bad_type blake3Bytes expectedHash expectedType raw env hhash hdec
    hbadType

/-- Accept-means-fidelity corollary for the executed BLAKE3 verifier `verifyEnvelope`. -/
theorem verifyEnvelope_ok_implies (expectedHash expectedType : Hash256) (raw payload : List UInt8)
    (h : verifyEnvelope expectedHash expectedType raw = Except.ok payload) :
    blake3Bytes raw = expectedHash ∧
      decodeEnvelopeBytes raw = some { typeAddr := expectedType, payload := payload } :=
  verifyEnvelopeWith_ok_implies blake3Bytes expectedHash expectedType raw payload h

/-- Concrete byte-length witness for the `StoreCap` demo payload (`24` bytes). -/
theorem demoPayloadStr_len : byteArrayLenU64 demoPayloadStr.toByteArray = 24 := by
  decide

/-- Concrete byte-length witness for the `MemFs` demo payload (`28` bytes). -/
theorem memHelloStr_len : byteArrayLenU64 memHelloStr.toByteArray = 28 := by
  decide

/-- Concrete non-vacuity witness: `verifyEnvelope` accepts the honestly encoded demo `IXOB`
envelope, rejects schema mismatch `demoTypeB` with `errTypeMismatch` (`71`), and rejects
`flipLastByte` 1-bit disk corruption with `errCorrupt` (`74`). -/
theorem verifyEnvelope_demo_witness :
    let raw := encodeEnvelopeBytes demoTypeA (bytesOfStr demoPayloadStr)
    let h := blake3Bytes raw
    verifyEnvelope h demoTypeA raw = Except.ok (bytesOfStr demoPayloadStr) ∧
    verifyEnvelope h demoTypeB raw = Except.error errTypeMismatch ∧
    verifyEnvelope h demoTypeA (flipLastByte raw) = Except.error errCorrupt := by
  intro raw h
  have hta : Hash256.WellBounded demoTypeA := by
    unfold Hash256.WellBounded demoTypeA Hash256.mk8
    decide
  have hlen : (bytesOfStr demoPayloadStr).length ≤ maxBlobPayload.toNat := by decide
  refine ⟨verifyEnvelope_accepts_honest demoTypeA (bytesOfStr demoPayloadStr) hta hlen, ?_, ?_⟩
  · apply verifyEnvelope_rejects_bad_type h demoTypeB raw
      { typeAddr := demoTypeA, payload := bytesOfStr demoPayloadStr } rfl
    · exact decodeEnvelopeBytes_encodeEnvelopeBytes demoTypeA (bytesOfStr demoPayloadStr) hta hlen
    · intro heq
      have : demoTypeA.h7 = demoTypeB.h7 := congrArg Hash256.h7 heq
      revert this; decide
  · apply verifyEnvelope_rejects_bad_hash h demoTypeA (flipLastByte raw)
    intro heq
    have hneq : Hash256.eq (blake3Bytes (flipLastByte raw)) h = false := by
      decide +kernel
    rw [heq] at hneq
    have htrue : Hash256.eq h h = true := (hash256_eq_iff h h).mpr rfl
    rw [htrue] at hneq
    cases hneq

end IxOS.ObjectStore
