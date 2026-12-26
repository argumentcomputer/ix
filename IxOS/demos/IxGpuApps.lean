import IxOS.Gpu

/-!
# 100% Pure-Ix GPU Compute, Isolation & Device-Probe SIPs (`IxGpuApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C, ZERO `NatLib`!**).

Imports the reusable `IxOS.Gpu` capability client library (`GpuCap`, `GpuReq` / `GpuResp`,
`encodeU32LeList` / `decodeU32LeList`, `u32ListEq`, `sumU32List`, prebuilt `"IXGP"` v1
kernel bytecodes, and `runGpuActor`) and exports TWO pure-Ix `EntryKind.actor` entrypoints:

1. `IxGpuMod.ixGpuComputeStep` (`EntryKind.actor`):
   End-to-end multi-kernel GPU compute + adversarial isolation client:
   - Probes device info (`tag=700 v0=backendKind v1=caps`).
   - Allocates `bufA` (`16B RO`), `bufB` (`16B RO`), `bufOut` (`16B RW`), uploads vectors,
     and executes three `"IXGP"` v1 SIMT kernels with zero-copy `PF_R` readback:
     - `vecAdd` (`[10,20,30,40] + [1,2,3,4] = [11,22,33,44]`, `tag=701 v0=1 v1=110`),
     - `saxpy` (`7*A + B = [71,142,213,284]`, `tag=702 v0=1 v1=710`),
     - `babyBearAdd` (exact mod `0x78000001` wrap -> `[0,30,0x77FFFFFF,0x78000000]`,
       `tag=703 v0=1 v1=4`).
   - Verifies 6/6 adversarial kernel & sub-context isolation controls (`tag=704 v0=6 v1=0`):
     1. static rejection of `badRoWriteBytecode` (`EINVAL = 22`),
     2. runtime buffer-level `RO` rejection on RW dispatch slot (`EACCES = 13`),
     3. cross-context read of parent `bufA` over attenuated `subCap` (`EACCES = 13`),
     4. quota overflow (`64B > 32B` sub-context quota, `ENOMEM = 12`),
     5. privilege escalation (`mintSubCtx` without `ctxMint`, `EACCES = 13`),
     6. valid `16B` alloc + free inside sub-context `32B` quota.
   - Frees buffers, destroys programs, sends root `quit 0`, logs `tag=705 v0=1 v1=0`, and
     exits `0` (or logs `tag=709 v0=stage v1=code` and exits `1` on any unexpected error).

2. `IxGpuMod.ixGpuProbeStep` (`EntryKind.actor`):
   Lightweight pure-Ix GPU device probe client (`getInfo` -> checks `backendKind != 0` and
   `maxMem > 0` -> logs `tag=706 v0=backendKind v1=caps` -> sends `quit 0` -> exits `0`),
   reused for live hardware Linux DRM (`/dev/dri/card0`) probe smoke verification.
-/

set_option autoImplicit false

namespace IxGpuMod

open IxOS.Fs (u64Eq)
open IxOS.Gpu

/-! ## Shared Helpers (Pure-Init, Zero `NatLib`) -/

private def respErrCode : GpuClientEvent → UInt64
  | GpuClientEvent.start => 900
  | GpuClientEvent.err code => code
  | GpuClientEvent.reply (GpuResp.err code) _ => code
  | GpuClientEvent.reply (GpuResp.okInfo _ _ _ _ _) _ => 901
  | GpuClientEvent.reply (GpuResp.okHandle _) _ => 902
  | GpuClientEvent.reply (GpuResp.okBytes _) _ => 903
  | GpuClientEvent.reply (GpuResp.okSubCtx _ _) _ => 904
  | GpuClientEvent.reply (GpuResp.okUnit _) _ => 905

private def u64NeZero (v : UInt64) : Bool :=
  !u64Eq v 0

/-! ## 1. Honest Multi-Kernel Compute + Isolation Actor (`ixGpuComputeStep`) -/

/-- Persistent handles and security counter carried across compute phases. -/
structure ComputeCtx where
  bufA      : UInt64
  bufB      : UInt64
  bufOut    : UInt64
  progVec   : UInt64
  progSaxpy : UInt64
  progBb    : UInt64
  subReq    : UInt64
  subResp   : UInt64
  subBuf    : UInt64
  secPassed : UInt64

private def emptyCtx : ComputeCtx :=
  { bufA := 0, bufB := 0, bufOut := 0
    progVec := 0, progSaxpy := 0, progBb := 0
    subReq := 0, subResp := 0, subBuf := 0, secPassed := 0 }

/-- Phase enum for `ixGpuComputeStep` (all nullary constructors -> immediate words). -/
inductive ComputePhase where
  | start
  | afterInfo
  | allocBufA
  | afterAllocA
  | afterAllocB
  | afterAllocOut
  | afterWriteA1
  | afterWriteB1
  | afterProgVec
  | afterDispVec
  | afterFenceVec
  | afterReadVec
  | createSaxpy
  | afterProgSaxpy
  | afterDispSaxpy
  | afterFenceSaxpy
  | afterReadSaxpy
  | writeBbA
  | afterWriteBbA
  | afterWriteBbB
  | afterProgBb
  | afterDispBb
  | afterFenceBb
  | afterReadBb
  | secBadProg
  | afterSecBadProg
  | afterSecRoDisp
  | afterMintSub
  | afterSubCrossRead
  | afterSubQuota
  | afterSubMint
  | afterSubAlloc
  | afterSubFree
  | freeBufA
  | afterFreeA
  | afterFreeB
  | afterFreeOut
  | afterDestroyVec
  | afterDestroySaxpy
  | afterDestroyBb
  | afterQuit
  | doneOk
  | doneFail

/-- User state for `ixGpuComputeStep`. -/
structure ComputeState where
  phase : ComputePhase
  ctx   : ComputeCtx

private def initComputeState : ComputeState :=
  { phase := ComputePhase.start, ctx := emptyCtx }

private def failCompute (ctx : ComputeCtx) (stage code : UInt64) : GpuAction ComputeState :=
  GpuAction.log 709 stage code { phase := ComputePhase.doneFail, ctx := ctx }

private def vecA1 : List UInt64 := [10, 20, 30, 40]
private def vecB1 : List UInt64 := [1, 2, 3, 4]
private def expectVecAdd : List UInt64 := [11, 22, 33, 44]
private def expectSaxpy : List UInt64 := [71, 142, 213, 284]

private def vecAbb : List UInt64 := [0x78000000, 10, 0x78000000, 0]
private def vecBbb : List UInt64 := [1, 20, 0x78000000, 0x78000000]
private def expectBbAdd : List UInt64 := [0, 30, 0x77FFFFFF, 0x78000000]

private def computeHandler (st : ComputeState) (ev : GpuClientEvent) : GpuAction ComputeState :=
  let ctx := st.ctx
  let subCap := GpuCap.ofSubCtx ctx.subReq ctx.subResp
  match st.phase with
  -- Stage 1: Probe device info
  | ComputePhase.start =>
    GpuAction.rpc GpuCap.root GpuCap.getInfoReq
      { phase := ComputePhase.afterInfo, ctx := ctx }
  | ComputePhase.afterInfo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okInfo backendKind maxMem _ caps _) _ =>
      if u64NeZero backendKind && u64NeZero maxMem then
        GpuAction.log 700 backendKind caps
          { phase := ComputePhase.allocBufA, ctx := ctx }
      else
        failCompute ctx 10 backendKind
    | _ => failCompute ctx 11 (respErrCode ev)

  -- Stage 2: Allocate bufA (16B RO), bufB (16B RO), bufOut (16B RW)
  | ComputePhase.allocBufA =>
    GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRO)
      { phase := ComputePhase.afterAllocA, ctx := ctx }
  | ComputePhase.afterAllocA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRO)
        { phase := ComputePhase.afterAllocB, ctx := { ctx with bufA := id } }
    | _ => failCompute ctx 12 (respErrCode ev)
  | ComputePhase.afterAllocB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRW)
        { phase := ComputePhase.afterAllocOut, ctx := { ctx with bufB := id } }
    | _ => failCompute ctx 13 (respErrCode ev)
  | ComputePhase.afterAllocOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      let ctx1 := { ctx with bufOut := id }
      GpuAction.rpc GpuCap.root (GpuCap.writeBufReq ctx1.bufA 0 (encodeU32LeList vecA1))
        { phase := ComputePhase.afterWriteA1, ctx := ctx1 }
    | _ => failCompute ctx 14 (respErrCode ev)

  -- Stage 3: Upload A = [10,20,30,40] and B = [1,2,3,4]
  | ComputePhase.afterWriteA1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written 16 then
        GpuAction.rpc GpuCap.root (GpuCap.writeBufReq ctx.bufB 0 (encodeU32LeList vecB1))
          { phase := ComputePhase.afterWriteB1, ctx := ctx }
      else
        failCompute ctx 15 written
    | _ => failCompute ctx 16 (respErrCode ev)
  | ComputePhase.afterWriteB1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written 16 then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq vecAddBytecode)
          { phase := ComputePhase.afterProgVec, ctx := ctx }
      else
        failCompute ctx 17 written
    | _ => failCompute ctx 18 (respErrCode ev)

  -- Stage 4: Kernel 1 — vecAdd (gridX = 8, push0 = 4, push1 = 0)
  | ComputePhase.afterProgVec =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq pid 8 ctx.bufA ctx.bufB ctx.bufOut 0 4 0)
        { phase := ComputePhase.afterDispVec, ctx := { ctx with progVec := pid } }
    | _ => failCompute ctx 20 (respErrCode ev)
  | ComputePhase.afterDispVec =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        { phase := ComputePhase.afterFenceVec, ctx := ctx }
    | _ => failCompute ctx 21 (respErrCode ev)
  | ComputePhase.afterFenceVec =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq ctx.bufOut 0 16)
        { phase := ComputePhase.afterReadVec, ctx := ctx }
    | _ => failCompute ctx 22 (respErrCode ev)
  | ComputePhase.afterReadVec =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let vals := decodeU32LeList bs
      if u32ListEq vals expectVecAdd then
        GpuAction.log 701 1 (sumU32List vals)
          { phase := ComputePhase.createSaxpy, ctx := ctx }
      else
        failCompute ctx 23 (sumU32List vals)
    | _ => failCompute ctx 24 (respErrCode ev)

  -- Stage 5: Kernel 2 — saxpy (alpha = 7: 7 * A + B, gridX = 8, push0 = 4, push1 = 7)
  | ComputePhase.createSaxpy =>
    GpuAction.rpc GpuCap.root (GpuCap.createProgramReq saxpyBytecode)
      { phase := ComputePhase.afterProgSaxpy, ctx := ctx }
  | ComputePhase.afterProgSaxpy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq pid 8 ctx.bufA ctx.bufB ctx.bufOut 0 4 7)
        { phase := ComputePhase.afterDispSaxpy, ctx := { ctx with progSaxpy := pid } }
    | _ => failCompute ctx 30 (respErrCode ev)
  | ComputePhase.afterDispSaxpy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        { phase := ComputePhase.afterFenceSaxpy, ctx := ctx }
    | _ => failCompute ctx 31 (respErrCode ev)
  | ComputePhase.afterFenceSaxpy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq ctx.bufOut 0 16)
        { phase := ComputePhase.afterReadSaxpy, ctx := ctx }
    | _ => failCompute ctx 32 (respErrCode ev)
  | ComputePhase.afterReadSaxpy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let vals := decodeU32LeList bs
      if u32ListEq vals expectSaxpy then
        GpuAction.log 702 1 (sumU32List vals)
          { phase := ComputePhase.writeBbA, ctx := ctx }
      else
        failCompute ctx 33 (sumU32List vals)
    | _ => failCompute ctx 34 (respErrCode ev)

  -- Stage 6: Kernel 3 — babyBearAdd (mod 0x78000001 wrap, gridX = 8, push0 = 4)
  | ComputePhase.writeBbA =>
    GpuAction.rpc GpuCap.root (GpuCap.writeBufReq ctx.bufA 0 (encodeU32LeList vecAbb))
      { phase := ComputePhase.afterWriteBbA, ctx := ctx }
  | ComputePhase.afterWriteBbA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written 16 then
        GpuAction.rpc GpuCap.root (GpuCap.writeBufReq ctx.bufB 0 (encodeU32LeList vecBbb))
          { phase := ComputePhase.afterWriteBbB, ctx := ctx }
      else
        failCompute ctx 40 written
    | _ => failCompute ctx 41 (respErrCode ev)
  | ComputePhase.afterWriteBbB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written 16 then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq babyBearAddBytecode)
          { phase := ComputePhase.afterProgBb, ctx := ctx }
      else
        failCompute ctx 42 written
    | _ => failCompute ctx 43 (respErrCode ev)
  | ComputePhase.afterProgBb =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq pid 8 ctx.bufA ctx.bufB ctx.bufOut 0 4 0)
        { phase := ComputePhase.afterDispBb, ctx := { ctx with progBb := pid } }
    | _ => failCompute ctx 44 (respErrCode ev)
  | ComputePhase.afterDispBb =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        { phase := ComputePhase.afterFenceBb, ctx := ctx }
    | _ => failCompute ctx 45 (respErrCode ev)
  | ComputePhase.afterFenceBb =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq ctx.bufOut 0 16)
        { phase := ComputePhase.afterReadBb, ctx := ctx }
    | _ => failCompute ctx 46 (respErrCode ev)
  | ComputePhase.afterReadBb =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let vals := decodeU32LeList bs
      if u32ListEq vals expectBbAdd then
        GpuAction.log 703 1 4
          { phase := ComputePhase.secBadProg, ctx := ctx }
      else
        failCompute ctx 47 (sumU32List vals)
    | _ => failCompute ctx 48 (respErrCode ev)

  -- Stage 7: Adversarial kernel & sub-context isolation controls (6 checks)
  | ComputePhase.secBadProg =>
    -- 7.1: Static validation MUST reject store to RO binding (EINVAL = 22)
    GpuAction.rpc GpuCap.root (GpuCap.createProgramReq badRoWriteBytecode)
      { phase := ComputePhase.afterSecBadProg, ctx := ctx }
  | ComputePhase.afterSecBadProg =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errInval then
        -- 7.2: Buffer-level RO MUST reject bufA (RO) bound to RW output slot buf2 (EACCES = 13)
        GpuAction.rpc GpuCap.root
          (GpuCap.dispatchReq ctx.progVec 8 ctx.bufA ctx.bufB ctx.bufA 0 4 0)
          { phase := ComputePhase.afterSecRoDisp
            ctx := { ctx with secPassed := ctx.secPassed + 1 } }
      else
        failCompute ctx 50 code
    | _ => failCompute ctx 51 (respErrCode ev)
  | ComputePhase.afterSecRoDisp =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errAcces then
        -- Mint attenuated sub-context: quota = 32B, flags = ctxCompute ||| ctxAlloc (no ctxMint!)
        GpuAction.rpc GpuCap.root (GpuCap.mintSubCtxReq 32 (ctxCompute ||| ctxAlloc))
          { phase := ComputePhase.afterMintSub
            ctx := { ctx with secPassed := ctx.secPassed + 1 } }
      else
        failCompute ctx 52 code
    | _ => failCompute ctx 53 (respErrCode ev)
  | ComputePhase.afterMintSub =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okSubCtx reqCid respCid) _ =>
      let ctx1 := { ctx with subReq := reqCid, subResp := respCid }
      let cap1 := GpuCap.ofSubCtx reqCid respCid
      -- 7.3: Cross-context isolation — sub-context MUST NOT read parent's bufA (EACCES = 13)
      GpuAction.rpc cap1 (GpuCap.readBufReq ctx1.bufA 0 16)
        { phase := ComputePhase.afterSubCrossRead, ctx := ctx1 }
    | _ => failCompute ctx 54 (respErrCode ev)
  | ComputePhase.afterSubCrossRead =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errAcces then
        -- 7.4: Quota enforcement — 64B allocation exceeds 32B quota (ENOMEM = 12)
        GpuAction.rpc subCap (GpuCap.allocBufReq 64 bufRW)
          { phase := ComputePhase.afterSubQuota
            ctx := { ctx with secPassed := ctx.secPassed + 1 } }
      else
        failCompute ctx 55 code
    | _ => failCompute ctx 56 (respErrCode ev)
  | ComputePhase.afterSubQuota =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errNoMem then
        -- 7.5: Attenuation — nested mintSubCtx without ctxMint MUST fail (EACCES = 13)
        GpuAction.rpc subCap (GpuCap.mintSubCtxReq 16 ctxCompute)
          { phase := ComputePhase.afterSubMint
            ctx := { ctx with secPassed := ctx.secPassed + 1 } }
      else
        failCompute ctx 57 code
    | _ => failCompute ctx 58 (respErrCode ev)
  | ComputePhase.afterSubMint =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errAcces then
        -- 7.6: Valid 16B alloc + free inside 32B sub-context quota MUST succeed
        GpuAction.rpc subCap (GpuCap.allocBufReq 16 bufRW)
          { phase := ComputePhase.afterSubAlloc
            ctx := { ctx with secPassed := ctx.secPassed + 1 } }
      else
        failCompute ctx 59 code
    | _ => failCompute ctx 60 (respErrCode ev)
  | ComputePhase.afterSubAlloc =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle sid) _ =>
      GpuAction.rpc subCap (GpuCap.freeBufReq sid)
        { phase := ComputePhase.afterSubFree, ctx := { ctx with subBuf := sid } }
    | _ => failCompute ctx 61 (respErrCode ev)
  | ComputePhase.afterSubFree =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      let passed := ctx.secPassed + 1
      GpuAction.log 704 passed 0
        { phase := ComputePhase.freeBufA, ctx := { ctx with secPassed := passed } }
    | _ => failCompute ctx 62 (respErrCode ev)

  -- Stage 8: Cleanly free buffers, destroy programs, shut down root GPU driver
  | ComputePhase.freeBufA =>
    GpuAction.rpc GpuCap.root (GpuCap.freeBufReq ctx.bufA)
      { phase := ComputePhase.afterFreeA, ctx := ctx }
  | ComputePhase.afterFreeA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq ctx.bufB)
        { phase := ComputePhase.afterFreeB, ctx := ctx }
    | _ => failCompute ctx 70 (respErrCode ev)
  | ComputePhase.afterFreeB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq ctx.bufOut)
        { phase := ComputePhase.afterFreeOut, ctx := ctx }
    | _ => failCompute ctx 71 (respErrCode ev)
  | ComputePhase.afterFreeOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq ctx.progVec)
        { phase := ComputePhase.afterDestroyVec, ctx := ctx }
    | _ => failCompute ctx 72 (respErrCode ev)
  | ComputePhase.afterDestroyVec =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq ctx.progSaxpy)
        { phase := ComputePhase.afterDestroySaxpy, ctx := ctx }
    | _ => failCompute ctx 73 (respErrCode ev)
  | ComputePhase.afterDestroySaxpy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq ctx.progBb)
        { phase := ComputePhase.afterDestroyBb, ctx := ctx }
    | _ => failCompute ctx 74 (respErrCode ev)
  | ComputePhase.afterDestroyBb =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.quitReq 0)
        { phase := ComputePhase.afterQuit, ctx := ctx }
    | _ => failCompute ctx 75 (respErrCode ev)
  | ComputePhase.afterQuit =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 705 1 0 { phase := ComputePhase.doneOk, ctx := ctx }
    | _ => failCompute ctx 76 (respErrCode ev)
  | ComputePhase.doneOk =>
    GpuAction.exit 0
  | ComputePhase.doneFail =>
    GpuAction.exit 1

/-- 100% pure-Ix multi-kernel GPU compute & isolation `:actor` entrypoint. -/
def ixGpuComputeStep (st : GpuDriverState ComputeState) (ev : GpuActorEvent) :
    GpuActorStep (GpuDriverState ComputeState) :=
  runGpuActor initComputeState computeHandler st ev

/-! ## 2. Lightweight Pure-Ix GPU Device Probe Actor (`ixGpuProbeStep`) -/

/-- Phase enum for `ixGpuProbeStep` (used for live hardware DRM probe smoke checks). -/
inductive ProbePhase where
  | start
  | afterInfo
  | sendQuit
  | afterQuit
  | doneOk
  | doneFail

private def probeHandler (st : ProbePhase) (ev : GpuClientEvent) : GpuAction ProbePhase :=
  match st with
  | ProbePhase.start =>
    GpuAction.rpc GpuCap.root GpuCap.getInfoReq ProbePhase.afterInfo
  | ProbePhase.afterInfo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okInfo backendKind maxMem _ caps _) _ =>
      if u64NeZero backendKind && u64NeZero maxMem then
        GpuAction.log 706 backendKind caps ProbePhase.sendQuit
      else
        GpuAction.log 709 80 backendKind ProbePhase.doneFail
    | _ =>
      GpuAction.log 709 81 (respErrCode ev) ProbePhase.doneFail
  | ProbePhase.sendQuit =>
    GpuAction.rpc GpuCap.root (GpuCap.quitReq 0) ProbePhase.afterQuit
  | ProbePhase.afterQuit =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.exit 0
    | _ =>
      GpuAction.log 709 82 (respErrCode ev) ProbePhase.doneFail
  | ProbePhase.doneOk =>
    GpuAction.exit 0
  | ProbePhase.doneFail =>
    GpuAction.exit 1

/-- 100% pure-Ix lightweight GPU device probe `:actor` entrypoint. -/
def ixGpuProbeStep (st : GpuDriverState ProbePhase) (ev : GpuActorEvent) :
    GpuActorStep (GpuDriverState ProbePhase) :=
  runGpuActor ProbePhase.start probeHandler st ev

end IxGpuMod
