import IxOS.Gpu

/-!
# 100% Pure-Ix Stage 2 GPU NTT & Multi-Chunk Compute Actor (`IxGpuStage2Apps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C, ZERO `NatLib`!**).

Imports `IxOS.Gpu` and exports `IxGpuS2Mod.ixGpuNttStep` (`EntryKind.actor`, driven by
`IxOS.Gpu.runGpuActor`), verifying five live GPU compute & isolation stages end-to-end:

1. **Device-to-device `fillBuf` + `copyBuf` + RO protection (`tag=800 v0=1 v1=2`)**:
   - Allocates `bufA` (`64B RW`), `bufB` (`64B RW`), `bufRo` (`64B RO`);
   - `fillBuf bufA 0 64 0xDEADBEEF` -> `okUnit 64`, `copyBuf bufA 0 bufB 0 64` -> `okUnit 64`,
     `readBuf bufB 0 16` -> `[0xDEADBEEF, 0xDEADBEEF, 0xDEADBEEF, 0xDEADBEEF]`;
   - Adversarial `fillBuf bufRo` and `copyBuf bufA -> bufRo` both fail closed with
     `GpuResp.err 13` (`EACCES`); frees `bufRo`.
2. **Multi-chunk > 4,093B Upload (`writeBufAll`) + `vecAdd` + `GpuReadAccum` (`tag=801 v0=2048 v1=2118656`)**:
   - Allocates `bufBigA` (`8192B RO`), `bufBigB` (`8192B RO`), `bufBigOut` (`8192B RW`);
   - Uploads `[1..2048]` and `[10, 10, ..., 10]` via `GpuAction.writeBufAll` (3 slabs each:
     `4092 + 4092 + 8` bytes), dispatches `vecAddBytecode` (`gridX = 2048`), waits on fence;
   - Streams `8192` bytes back across 3 zero-copy `PF_R` slabs via `GpuReadAccum`, verifies
     exact sum `sum(1..2048) + 2048 * 10 = 2098176 + 20480 = 2118656`; frees big buffers &
     destroys `progAdd`.
3. **Live 16-Point Radix-2 BabyBear NTT → INTT Round-Trip (`p = 0x78000001`, `tag=802` / `tag=803`)**:
   - Polynomial `poly = [1, 2, ..., 15, 0x78000000]` (including boundary element `p - 1`);
   - Bit-reverses `poly` in pure Ix, converts to Montgomery form on GPU via
     `babyBearMontMulBytecode` with `fillBuf bufConst ... babyBearR2`;
   - Executes 4 forward DIT butterfly stages (`babyBearNttButterflyBytecode`, `gridX = 8`,
     `logHalf = 0..3`, `halfMask = 0, 1, 3, 7`), verifies non-trivial forward Montgomery
     evaluations (`tag=802 v0=1 v1=16`);
   - Bit-reverses the 16 forward Montgomery evaluations in pure Ix, executes 4 inverse DIT
     butterfly stages, scales by plain `babyBearInv16 = 0x70800001` (simultaneously exiting
     Montgomery form in one GPU pass), and asserts bit-for-bit `recovered == poly`
     (`tag=803 v0=1 v1=16`).
4. **Attenuated Sub-Context Independent BabyBear MontMul + Parent Isolation (`tag=804 v0=1 v1=4`)**:
   - Mints sub-context (`quota = 65536`, `flags = ctxCompute ||| ctxAlloc`);
   - Over `subCap` (`sendChan`/`recvChan`), allocates 3 buffers, uploads Montgomery-encoded
     `[3, 7, p-1, 12345]` and `[5, 11, p-1, 67890]`, executes `babyBearMontMulBytecode`
     (`gridX = 4`), asserts exact Montgomery products for `[15, 77, 1, 838102050]`, frees
     sub-context resources, and verifies parent `bufA` still equals `poly`.
5. **Clean Teardown & Root Shutdown (`tag=805 v0=1 v1=0`)**:
   - Frees all remaining parent buffers/programs, sends `quit 0`, logs `tag=805`, exits `0`
     (on any unexpected failure, logs `tag=809 v0=stage v1=code` and exits `1`).
-/

set_option autoImplicit false

namespace IxGpuS2Mod

open IxOS.Fs (u64Eq u64Lt)
open IxOS.Gpu

/-! ## 1. Pure-Init Zero-`NatLib` Helpers & Precomputed BabyBear Constants -/

private def respErrCode : GpuClientEvent → UInt64
  | GpuClientEvent.start => 900
  | GpuClientEvent.err code => code
  | GpuClientEvent.reply (GpuResp.err code) _ => code
  | GpuClientEvent.reply (GpuResp.okInfo _ _ _ _ _) _ => 901
  | GpuClientEvent.reply (GpuResp.okHandle _) _ => 902
  | GpuClientEvent.reply (GpuResp.okBytes _) _ => 903
  | GpuClientEvent.reply (GpuResp.okSubCtx _ _) _ => 904
  | GpuClientEvent.reply (GpuResp.okUnit _) _ => 905

private theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private def genSeqGo (cur : UInt64) (acc : List UInt64) : List UInt64 :=
  match _h : cur.toNat with
  | 0 => acc
  | _ + 1 => genSeqGo (cur - 1) (cur :: acc)
termination_by cur.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Generate `[1, 2, ..., n]` tail-recursively using a pure `UInt64` counter (zero `NatLib`). -/
private def genSeq (n : UInt64) : List UInt64 :=
  genSeqGo n []

private def repeatU64Go (val rem : UInt64) (acc : List UInt64) : List UInt64 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatU64Go val (rem - 1) (val :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Generate `n` copies of `val` tail-recursively using a pure `UInt64` counter (zero `NatLib`). -/
private def repeatU64 (n val : UInt64) : List UInt64 :=
  repeatU64Go val n []

/-- Exact 4-bit reversal permutation of a 16-element `List UInt64` (zero `NatLib`). -/
private def bitRev16List : List UInt64 → List UInt64
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] =>
    [x0, x8, x4, x12, x2, x10, x6, x14, x1, x9, x5, x13, x3, x11, x7, x15]
  | xs => xs

-- Stage 1 test pattern
private def fillWord : UInt64 := 0xDEADBEEF
private def expectFill4 : List UInt64 :=
  [0xDEADBEEF, 0xDEADBEEF, 0xDEADBEEF, 0xDEADBEEF]

-- Stage 2 multi-chunk parameters (2,048 words = 8,192 bytes -> 3 chunks of 4092 + 4092 + 8)
private def bigWords : UInt64 := 2048
private def bigBytes : UInt64 := 8192
private def expectBigSum : UInt64 := 2118656

-- Stage 3 input polynomial (contains boundary element p - 1 = 0x78000000)
private def poly : List UInt64 :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x78000000]

-- Forward 16-point BabyBear Montgomery twiddle tables for omega16 = 0x0BB4C4E4
private def fwdTw0 : List UInt64 := [268435454]
private def fwdTw1 : List UInt64 := [268435454, 473486609]
private def fwdTw2 : List UInt64 := [268435454, 1032137103, 473486609, 1964242958]
private def fwdTw3 : List UInt64 :=
  [268435454, 1594287233, 1032137103, 1173759574, 473486609, 1844575452, 1964242958, 270522423]

-- Inverse 16-point BabyBear Montgomery twiddle tables for omega16Inv = 0x21CEED5A
private def invTw0 : List UInt64 := [268435454]
private def invTw1 : List UInt64 := [268435454, 1539779312]
private def invTw2 : List UInt64 := [268435454, 49022963, 1539779312, 981128818]
private def invTw3 : List UInt64 :=
  [268435454, 1742743498, 49022963, 168690469, 1539779312, 839506347, 981128818, 418978688]

-- Expected forward Montgomery NTT evaluations of `poly` (verified against `IxOS.GpuIR`)
private def expectFwdMont : List UInt64 :=
  [1744830211, 51816215, 1472447373, 1812214397, 100629928, 575650888, 1255497266, 1569579707,
   402653165, 533327431, 749661066, 1844905211, 1644200571, 1270156423, 12055293, 1334937645]

-- Stage 4 sub-context BabyBear Montgomery multiply vectors:
--   subVecA       = bbToMont [3, 7, 0x78000000, 12345]
--   subVecB       = bbToMont [5, 11, 0x78000000, 67890]
--   expectSubProd = bbToMont [15, 77, 1, 838102050]
private def subVecA : List UInt64 :=
  [805306362, 1879048178, 1744830467, 2013239585]

private def subVecB : List UInt64 :=
  [1342177270, 939524073, 1744830467, 2013121089]

private def expectSubProd : List UInt64 :=
  [2013265889, 536870748, 268435454, 225314881]

private def nttTwiddles (isInv stage : UInt64) : List UInt64 :=
  if u64Eq isInv 0 then
    if u64Eq stage 0 then fwdTw0
    else if u64Eq stage 1 then fwdTw1
    else if u64Eq stage 2 then fwdTw2
    else fwdTw3
  else
    if u64Eq stage 0 then invTw0
    else if u64Eq stage 1 then invTw1
    else if u64Eq stage 2 then invTw2
    else invTw3

private def nttHalfMask (stage : UInt64) : UInt64 :=
  if u64Eq stage 0 then 0
  else if u64Eq stage 1 then 1
  else if u64Eq stage 2 then 3
  else 7

private def nttTwiddleBytes (stage : UInt64) : UInt64 :=
  if u64Eq stage 0 then 4
  else if u64Eq stage 1 then 8
  else if u64Eq stage 2 then 16
  else 32

/-! ### Compile-Time Parity Checks Against `IxOS.GpuIR` (Zero Runtime Footprint) -/

private theorem ntt_twiddles_match_gpuir :
    let w1 := IxOS.GpuIR.bbToMont IxOS.GpuIR.babyBearOmega16
    let w2 := IxOS.GpuIR.bbMontMul w1 w1
    let w4 := IxOS.GpuIR.bbMontMul w2 w2
    let iw1 := IxOS.GpuIR.bbToMont IxOS.GpuIR.babyBearOmega16Inv
    let iw2 := IxOS.GpuIR.bbMontMul iw1 iw1
    let iw4 := IxOS.GpuIR.bbMontMul iw2 iw2
    fwdTw0 = [IxOS.GpuIR.babyBearR.toUInt64] ∧
    fwdTw1 = [IxOS.GpuIR.babyBearR.toUInt64, w4.toUInt64] ∧
    fwdTw2 = (IxOS.GpuIR.bbMontPowers w2 4).map UInt32.toUInt64 ∧
    fwdTw3 = (IxOS.GpuIR.bbMontPowers w1 8).map UInt32.toUInt64 ∧
    invTw0 = [IxOS.GpuIR.babyBearR.toUInt64] ∧
    invTw1 = [IxOS.GpuIR.babyBearR.toUInt64, iw4.toUInt64] ∧
    invTw2 = (IxOS.GpuIR.bbMontPowers iw2 4).map UInt32.toUInt64 ∧
    invTw3 = (IxOS.GpuIR.bbMontPowers iw1 8).map UInt32.toUInt64 := by
  decide

private theorem subctx_mont_vecs_match_gpuir :
    subVecA = ([3, 7, 0x78000000, 12345] : List UInt32).map
      (fun x => (IxOS.GpuIR.bbToMont x).toUInt64) ∧
    subVecB = ([5, 11, 0x78000000, 67890] : List UInt32).map
      (fun x => (IxOS.GpuIR.bbToMont x).toUInt64) ∧
    expectSubProd = ([15, 77, 1, 838102050] : List UInt32).map
      (fun x => (IxOS.GpuIR.bbToMont x).toUInt64) := by
  decide

/-! ## 2. Factored Per-Stage State Machine (`ixGpuNttStep`) -/

/-- Persistent parent-context GPU handles carried across Stages 3–5. -/
structure ParentCtx where
  bufA     : UInt64
  bufB     : UInt64
  progMont : UInt64
  progNtt  : UInt64
  bufTw    : UInt64
  bufConst : UInt64

/-- Stage 1 phases: device-side `fillBuf`, `copyBuf`, and RO `EACCES` checks. -/
inductive S1Phase where
  | start
  | afterAllocA
  | afterAllocB
  | afterAllocRo
  | afterFillA
  | afterCopyAB
  | afterReadB
  | afterFillRo
  | afterCopyRo
  | afterFreeRo

/-- Stage 2 phases: 8 KiB multi-chunk `writeBufAll`, `vecAdd`, and `GpuReadAccum`. -/
inductive S2Phase where
  | allocBigA
  | afterAllocBigA
  | afterAllocBigB
  | afterAllocBigOut
  | afterWriteBigA
  | afterWriteBigB
  | afterProgAdd
  | afterDispAdd
  | afterFenceAdd
  | afterReadBigChunk
  | afterFreeBigA
  | afterFreeBigB
  | afterFreeBigOut
  | afterDestroyAdd

/-- Stage 3 phases: 16-pt radix-2 BabyBear NTT -> INTT round-trip. -/
inductive S3Phase where
  | createProgMont
  | afterProgMont
  | afterProgNtt
  | afterAllocTw
  | afterAllocConst
  | afterWritePoly
  | afterFillR2
  | afterDispToMont
  | afterFenceToMont
  | nttAfterWriteTw
  | nttAfterDisp
  | nttAfterFence
  | afterReadFwd
  | writeBitRevFwd
  | afterWriteBitRevFwd
  | afterFillInv16
  | afterDispScale
  | afterFenceScale
  | afterReadInv

/-- Stage 4 phases: attenuated sub-context BabyBear MontMul + parent isolation. -/
inductive S4Phase where
  | mintSub
  | afterMintSub
  | afterSubAllocA
  | afterSubAllocB
  | afterSubAllocOut
  | afterSubWriteA
  | afterSubWriteB
  | afterSubProg
  | afterSubDisp
  | afterSubFence
  | afterSubRead
  | afterSubFreeA
  | afterSubFreeB
  | afterSubFreeOut
  | afterSubDestroy
  | afterVerifyParent

/-- Stage 5 phases: clean parent teardown & root shutdown. -/
inductive S5Phase where
  | freeParentA
  | afterFreeParentA
  | afterFreeParentB
  | afterFreeTw
  | afterFreeConst
  | afterDestroyMont
  | afterDestroyNtt
  | afterQuit
  | doneOk

/-- Factored user state for `ixGpuNttStep`: each stage carries only its own live handles. -/
inductive Stage2State where
  | s1 (p : S1Phase) (bufA bufB bufRo : UInt64)
  | s2 (p : S2Phase) (bufA bufB bigA bigB bigOut progAdd chunks : UInt64)
       (readAcc : GpuReadAccum)
  | s3 (p : S3Phase) (par : ParentCtx) (nttDir nttStage : UInt64) (nttTmp : List UInt64)
  | s4 (p : S4Phase) (par : ParentCtx) (subReq subResp subA subB subOut subProg : UInt64)
  | s5 (p : S5Phase) (par : ParentCtx)
  | doneFail

private def initStage2State : Stage2State :=
  Stage2State.s1 S1Phase.start 0 0 0

private def failStage2 (stage code : UInt64) : GpuAction Stage2State :=
  GpuAction.log 809 stage code Stage2State.doneFail

/-! ### Stage 1 Handler (`fillBuf` + `copyBuf` + RO Protection) -/

private def handleS1 (p : S1Phase) (bufA bufB bufRo : UInt64)
    (ev : GpuClientEvent) : GpuAction Stage2State :=
  match p with
  | S1Phase.start =>
    GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
      (Stage2State.s1 S1Phase.afterAllocA bufA bufB bufRo)
  | S1Phase.afterAllocA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
        (Stage2State.s1 S1Phase.afterAllocB id bufB bufRo)
    | _ => failStage2 10 (respErrCode ev)
  | S1Phase.afterAllocB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRO)
        (Stage2State.s1 S1Phase.afterAllocRo bufA id bufRo)
    | _ => failStage2 11 (respErrCode ev)
  | S1Phase.afterAllocRo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.fillBufReq bufA 0 64 fillWord)
        (Stage2State.s1 S1Phase.afterFillA bufA bufB id)
    | _ => failStage2 12 (respErrCode ev)
  | S1Phase.afterFillA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.copyBufReq bufA 0 bufB 0 64)
          (Stage2State.s1 S1Phase.afterCopyAB bufA bufB bufRo)
      else
        failStage2 13 n
    | _ => failStage2 14 (respErrCode ev)
  | S1Phase.afterCopyAB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.readBufReq bufB 0 16)
          (Stage2State.s1 S1Phase.afterReadB bufA bufB bufRo)
      else
        failStage2 15 n
    | _ => failStage2 16 (respErrCode ev)
  | S1Phase.afterReadB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      if u32ListEq (decodeU32LeList bs) expectFill4 then
        GpuAction.rpc GpuCap.root (GpuCap.fillBufReq bufRo 0 16 0x12345678)
          (Stage2State.s1 S1Phase.afterFillRo bufA bufB bufRo)
      else
        failStage2 17 1
    | _ => failStage2 18 (respErrCode ev)
  | S1Phase.afterFillRo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errAcces then
        GpuAction.rpc GpuCap.root (GpuCap.copyBufReq bufA 0 bufRo 0 16)
          (Stage2State.s1 S1Phase.afterCopyRo bufA bufB bufRo)
      else
        failStage2 19 code
    | _ => failStage2 20 (respErrCode ev)
  | S1Phase.afterCopyRo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.err code) _ =>
      if u64Eq code errAcces then
        GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufRo)
          (Stage2State.s1 S1Phase.afterFreeRo bufA bufB bufRo)
      else
        failStage2 21 code
    | _ => failStage2 22 (respErrCode ev)
  | S1Phase.afterFreeRo =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 800 1 2
        (Stage2State.s2 S2Phase.allocBigA bufA bufB 0 0 0 0 0 (GpuReadAccum.init 0 0))
    | _ => failStage2 23 (respErrCode ev)

/-! ### Stage 2 Handler (8 KiB Multi-Chunk `writeBufAll` + `vecAdd` + `GpuReadAccum`) -/

private def handleS2 (p : S2Phase)
    (bufA bufB bigA bigB bigOut progAdd chunks : UInt64)
    (readAcc : GpuReadAccum) (ev : GpuClientEvent) : GpuAction Stage2State :=
  match p with
  | S2Phase.allocBigA =>
    GpuAction.rpc GpuCap.root (GpuCap.allocBufReq bigBytes bufRO)
      (Stage2State.s2 S2Phase.afterAllocBigA bufA bufB bigA bigB bigOut progAdd chunks readAcc)
  | S2Phase.afterAllocBigA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq bigBytes bufRO)
        (Stage2State.s2 S2Phase.afterAllocBigB bufA bufB id bigB bigOut progAdd chunks readAcc)
    | _ => failStage2 24 (respErrCode ev)
  | S2Phase.afterAllocBigB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq bigBytes bufRW)
        (Stage2State.s2 S2Phase.afterAllocBigOut bufA bufB bigA id bigOut progAdd chunks readAcc)
    | _ => failStage2 25 (respErrCode ev)
  | S2Phase.afterAllocBigOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      let chunksA := splitU32Chunks (genSeq bigWords)
      GpuAction.writeBufAll GpuCap.root bigA 0 chunksA
        (Stage2State.s2 S2Phase.afterWriteBigA bufA bufB bigA bigB id progAdd chunks readAcc)
    | _ => failStage2 26 (respErrCode ev)
  | S2Phase.afterWriteBigA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written bigBytes then
        let chunksB := splitU32Chunks (repeatU64 bigWords 10)
        GpuAction.writeBufAll GpuCap.root bigB 0 chunksB
          (Stage2State.s2 S2Phase.afterWriteBigB bufA bufB bigA bigB bigOut progAdd chunks readAcc)
      else
        failStage2 27 written
    | _ => failStage2 28 (respErrCode ev)
  | S2Phase.afterWriteBigB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit written) _ =>
      if u64Eq written bigBytes then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq vecAddBytecode)
          (Stage2State.s2 S2Phase.afterProgAdd bufA bufB bigA bigB bigOut progAdd chunks readAcc)
      else
        failStage2 29 written
    | _ => failStage2 30 (respErrCode ev)
  | S2Phase.afterProgAdd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq pid bigWords bigA bigB bigOut 0 bigWords 0)
        (Stage2State.s2 S2Phase.afterDispAdd bufA bufB bigA bigB bigOut pid chunks readAcc)
    | _ => failStage2 31 (respErrCode ev)
  | S2Phase.afterDispAdd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage2State.s2 S2Phase.afterFenceAdd bufA bufB bigA bigB bigOut progAdd chunks readAcc)
    | _ => failStage2 32 (respErrCode ev)
  | S2Phase.afterFenceAdd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      let r0 := GpuReadAccum.init 0 bigBytes
      GpuAction.rpc GpuCap.root (r0.nextReq bigOut)
        (Stage2State.s2 S2Phase.afterReadBigChunk bufA bufB bigA bigB bigOut progAdd 0 r0)
    | _ => failStage2 33 (respErrCode ev)
  | S2Phase.afterReadBigChunk =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let r1 := readAcc.pushChunk bs
      let chunks1 := chunks + 1
      if r1.isDone then
        let totalSum := sumU32List r1.finish
        if u64Eq totalSum expectBigSum && u64Eq chunks1 3 then
          GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bigA)
            (Stage2State.s2 S2Phase.afterFreeBigA bufA bufB bigA bigB bigOut progAdd chunks1
              (GpuReadAccum.init 0 0))
        else
          failStage2 34 totalSum
      else
        GpuAction.rpc GpuCap.root (r1.nextReq bigOut)
          (Stage2State.s2 S2Phase.afterReadBigChunk bufA bufB bigA bigB bigOut progAdd chunks1 r1)
    | _ => failStage2 35 (respErrCode ev)
  | S2Phase.afterFreeBigA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bigB)
        (Stage2State.s2 S2Phase.afterFreeBigB bufA bufB 0 bigB bigOut progAdd chunks readAcc)
    | _ => failStage2 36 (respErrCode ev)
  | S2Phase.afterFreeBigB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bigOut)
        (Stage2State.s2 S2Phase.afterFreeBigOut bufA bufB 0 0 bigOut progAdd chunks readAcc)
    | _ => failStage2 37 (respErrCode ev)
  | S2Phase.afterFreeBigOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq progAdd)
        (Stage2State.s2 S2Phase.afterDestroyAdd bufA bufB 0 0 0 progAdd chunks readAcc)
    | _ => failStage2 38 (respErrCode ev)
  | S2Phase.afterDestroyAdd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      let par0 : ParentCtx :=
        { bufA := bufA, bufB := bufB, progMont := 0, progNtt := 0, bufTw := 0, bufConst := 0 }
      GpuAction.log 801 bigWords expectBigSum
        (Stage2State.s3 S3Phase.createProgMont par0 0 0 [])
    | _ => failStage2 39 (respErrCode ev)

/-! ### Stage 3 Handler (Live 16-Point Radix-2 BabyBear NTT → INTT Round-Trip) -/

private def handleS3 (p : S3Phase) (par : ParentCtx) (nttDir nttStage : UInt64)
    (nttTmp : List UInt64) (ev : GpuClientEvent) : GpuAction Stage2State :=
  match p with
  | S3Phase.createProgMont =>
    GpuAction.rpc GpuCap.root (GpuCap.createProgramReq babyBearMontMulBytecode)
      (Stage2State.s3 S3Phase.afterProgMont par nttDir nttStage nttTmp)
  | S3Phase.afterProgMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.createProgramReq babyBearNttButterflyBytecode)
        (Stage2State.s3 S3Phase.afterProgNtt { par with progMont := pid } nttDir nttStage nttTmp)
    | _ => failStage2 40 (respErrCode ev)
  | S3Phase.afterProgNtt =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 32 bufRO)
        (Stage2State.s3 S3Phase.afterAllocTw { par with progNtt := pid } nttDir nttStage nttTmp)
    | _ => failStage2 41 (respErrCode ev)
  | S3Phase.afterAllocTw =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      -- `bufConst` is RW so device-side `fillBuf` can populate `babyBearR2` and `babyBearInv16`
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
        (Stage2State.s3 S3Phase.afterAllocConst { par with bufTw := id } nttDir nttStage nttTmp)
    | _ => failStage2 42 (respErrCode ev)
  | S3Phase.afterAllocConst =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      let par1 := { par with bufConst := id }
      GpuAction.rpc GpuCap.root
        (GpuCap.writeBufReq par1.bufA 0 (encodeU32LeList (bitRev16List poly)))
        (Stage2State.s3 S3Phase.afterWritePoly par1 nttDir nttStage nttTmp)
    | _ => failStage2 43 (respErrCode ev)
  | S3Phase.afterWritePoly =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.fillBufReq par.bufConst 0 64 babyBearR2)
          (Stage2State.s3 S3Phase.afterFillR2 par nttDir nttStage nttTmp)
      else
        failStage2 44 n
    | _ => failStage2 45 (respErrCode ev)
  | S3Phase.afterFillR2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root
          (GpuCap.dispatchReq par.progMont 16 par.bufA par.bufConst par.bufB 0 16 0)
          (Stage2State.s3 S3Phase.afterDispToMont par nttDir nttStage nttTmp)
      else
        failStage2 46 n
    | _ => failStage2 47 (respErrCode ev)
  | S3Phase.afterDispToMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage2State.s3 S3Phase.afterFenceToMont par nttDir nttStage nttTmp)
    | _ => failStage2 48 (respErrCode ev)
  | S3Phase.afterFenceToMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.writeBufReq par.bufTw 0 (encodeU32LeList (nttTwiddles 0 0)))
        (Stage2State.s3 S3Phase.nttAfterWriteTw par 0 0 [])
    | _ => failStage2 49 (respErrCode ev)
  | S3Phase.nttAfterWriteTw =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n (nttTwiddleBytes nttStage) then
        let isOdd := u64Eq (nttStage &&& 1) 1
        let inBuf := if isOdd then par.bufA else par.bufB
        let outBuf := if isOdd then par.bufB else par.bufA
        GpuAction.rpc GpuCap.root
          (GpuCap.dispatchReq par.progNtt 8 inBuf par.bufTw outBuf 0
            nttStage (nttHalfMask nttStage))
          (Stage2State.s3 S3Phase.nttAfterDisp par nttDir nttStage nttTmp)
      else
        failStage2 50 n
    | _ => failStage2 51 (respErrCode ev)
  | S3Phase.nttAfterDisp =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage2State.s3 S3Phase.nttAfterFence par nttDir nttStage nttTmp)
    | _ => failStage2 52 (respErrCode ev)
  | S3Phase.nttAfterFence =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      if u64Lt nttStage 3 then
        let nextStage := nttStage + 1
        GpuAction.rpc GpuCap.root
          (GpuCap.writeBufReq par.bufTw 0 (encodeU32LeList (nttTwiddles nttDir nextStage)))
          (Stage2State.s3 S3Phase.nttAfterWriteTw par nttDir nextStage nttTmp)
      else if u64Eq nttDir 0 then
        GpuAction.rpc GpuCap.root (GpuCap.readBufReq par.bufB 0 64)
          (Stage2State.s3 S3Phase.afterReadFwd par nttDir nttStage nttTmp)
      else
        GpuAction.rpc GpuCap.root (GpuCap.fillBufReq par.bufConst 0 64 babyBearInv16)
          (Stage2State.s3 S3Phase.afterFillInv16 par nttDir nttStage nttTmp)
    | _ => failStage2 53 (respErrCode ev)
  | S3Phase.afterReadFwd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let fwdMont := decodeU32LeList bs
      if !u32ListEq fwdMont poly && u32ListEq fwdMont expectFwdMont then
        GpuAction.log 802 1 16
          (Stage2State.s3 S3Phase.writeBitRevFwd par 1 0 (bitRev16List fwdMont))
      else
        failStage2 54 1
    | _ => failStage2 55 (respErrCode ev)
  | S3Phase.writeBitRevFwd =>
    GpuAction.rpc GpuCap.root
      (GpuCap.writeBufReq par.bufB 0 (encodeU32LeList nttTmp))
      (Stage2State.s3 S3Phase.afterWriteBitRevFwd par 1 0 [])
  | S3Phase.afterWriteBitRevFwd =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root
          (GpuCap.writeBufReq par.bufTw 0 (encodeU32LeList (nttTwiddles 1 0)))
          (Stage2State.s3 S3Phase.nttAfterWriteTw par 1 0 [])
      else
        failStage2 56 n
    | _ => failStage2 57 (respErrCode ev)
  | S3Phase.afterFillInv16 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root
          (GpuCap.dispatchReq par.progMont 16 par.bufB par.bufConst par.bufA 0 16 0)
          (Stage2State.s3 S3Phase.afterDispScale par nttDir nttStage nttTmp)
      else
        failStage2 58 n
    | _ => failStage2 59 (respErrCode ev)
  | S3Phase.afterDispScale =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage2State.s3 S3Phase.afterFenceScale par nttDir nttStage nttTmp)
    | _ => failStage2 60 (respErrCode ev)
  | S3Phase.afterFenceScale =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq par.bufA 0 64)
        (Stage2State.s3 S3Phase.afterReadInv par nttDir nttStage nttTmp)
    | _ => failStage2 61 (respErrCode ev)
  | S3Phase.afterReadInv =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let recovered := decodeU32LeList bs
      if u32ListEq recovered poly then
        GpuAction.log 803 1 16
          (Stage2State.s4 S4Phase.mintSub par 0 0 0 0 0 0)
      else
        failStage2 62 (sumU32List recovered)
    | _ => failStage2 63 (respErrCode ev)

/-! ### Stage 4 Handler (Attenuated Sub-Context BabyBear MontMul + Parent Isolation) -/

private def handleS4 (p : S4Phase) (par : ParentCtx)
    (subReq subResp subA subB subOut subProg : UInt64)
    (ev : GpuClientEvent) : GpuAction Stage2State :=
  let subCap := GpuCap.ofSubCtx subReq subResp
  match p with
  | S4Phase.mintSub =>
    GpuAction.rpc GpuCap.root (GpuCap.mintSubCtxReq 65536 (ctxCompute ||| ctxAlloc))
      (Stage2State.s4 S4Phase.afterMintSub par subReq subResp subA subB subOut subProg)
  | S4Phase.afterMintSub =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okSubCtx reqCid respCid) _ =>
      let cap1 := GpuCap.ofSubCtx reqCid respCid
      GpuAction.rpc cap1 (GpuCap.allocBufReq 16 bufRO)
        (Stage2State.s4 S4Phase.afterSubAllocA par reqCid respCid subA subB subOut subProg)
    | _ => failStage2 64 (respErrCode ev)
  | S4Phase.afterSubAllocA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc subCap (GpuCap.allocBufReq 16 bufRO)
        (Stage2State.s4 S4Phase.afterSubAllocB par subReq subResp id subB subOut subProg)
    | _ => failStage2 65 (respErrCode ev)
  | S4Phase.afterSubAllocB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc subCap (GpuCap.allocBufReq 16 bufRW)
        (Stage2State.s4 S4Phase.afterSubAllocOut par subReq subResp subA id subOut subProg)
    | _ => failStage2 66 (respErrCode ev)
  | S4Phase.afterSubAllocOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc subCap (GpuCap.writeBufReq subA 0 (encodeU32LeList subVecA))
        (Stage2State.s4 S4Phase.afterSubWriteA par subReq subResp subA subB id subProg)
    | _ => failStage2 67 (respErrCode ev)
  | S4Phase.afterSubWriteA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 16 then
        GpuAction.rpc subCap (GpuCap.writeBufReq subB 0 (encodeU32LeList subVecB))
          (Stage2State.s4 S4Phase.afterSubWriteB par subReq subResp subA subB subOut subProg)
      else
        failStage2 68 n
    | _ => failStage2 69 (respErrCode ev)
  | S4Phase.afterSubWriteB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 16 then
        GpuAction.rpc subCap (GpuCap.createProgramReq babyBearMontMulBytecode)
          (Stage2State.s4 S4Phase.afterSubProg par subReq subResp subA subB subOut subProg)
      else
        failStage2 70 n
    | _ => failStage2 71 (respErrCode ev)
  | S4Phase.afterSubProg =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc subCap
        (GpuCap.dispatchReq pid 4 subA subB subOut 0 4 0)
        (Stage2State.s4 S4Phase.afterSubDisp par subReq subResp subA subB subOut pid)
    | _ => failStage2 72 (respErrCode ev)
  | S4Phase.afterSubDisp =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc subCap (GpuCap.waitFenceReq fid)
        (Stage2State.s4 S4Phase.afterSubFence par subReq subResp subA subB subOut subProg)
    | _ => failStage2 73 (respErrCode ev)
  | S4Phase.afterSubFence =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc subCap (GpuCap.readBufReq subOut 0 16)
        (Stage2State.s4 S4Phase.afterSubRead par subReq subResp subA subB subOut subProg)
    | _ => failStage2 74 (respErrCode ev)
  | S4Phase.afterSubRead =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      if u32ListEq (decodeU32LeList bs) expectSubProd then
        GpuAction.rpc subCap (GpuCap.freeBufReq subA)
          (Stage2State.s4 S4Phase.afterSubFreeA par subReq subResp subA subB subOut subProg)
      else
        failStage2 75 1
    | _ => failStage2 76 (respErrCode ev)
  | S4Phase.afterSubFreeA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc subCap (GpuCap.freeBufReq subB)
        (Stage2State.s4 S4Phase.afterSubFreeB par subReq subResp 0 subB subOut subProg)
    | _ => failStage2 77 (respErrCode ev)
  | S4Phase.afterSubFreeB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc subCap (GpuCap.freeBufReq subOut)
        (Stage2State.s4 S4Phase.afterSubFreeOut par subReq subResp 0 0 subOut subProg)
    | _ => failStage2 78 (respErrCode ev)
  | S4Phase.afterSubFreeOut =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc subCap (GpuCap.destroyProgramReq subProg)
        (Stage2State.s4 S4Phase.afterSubDestroy par subReq subResp 0 0 0 subProg)
    | _ => failStage2 79 (respErrCode ev)
  | S4Phase.afterSubDestroy =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq par.bufA 0 64)
        (Stage2State.s4 S4Phase.afterVerifyParent par subReq subResp 0 0 0 0)
    | _ => failStage2 80 (respErrCode ev)
  | S4Phase.afterVerifyParent =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      if u32ListEq (decodeU32LeList bs) poly then
        GpuAction.log 804 1 4
          (Stage2State.s5 S5Phase.freeParentA par)
      else
        failStage2 81 1
    | _ => failStage2 82 (respErrCode ev)

/-! ### Stage 5 Handler (Clean Teardown & Root Shutdown) -/

private def handleS5 (p : S5Phase) (par : ParentCtx)
    (ev : GpuClientEvent) : GpuAction Stage2State :=
  match p with
  | S5Phase.freeParentA =>
    GpuAction.rpc GpuCap.root (GpuCap.freeBufReq par.bufA)
      (Stage2State.s5 S5Phase.afterFreeParentA par)
  | S5Phase.afterFreeParentA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq par.bufB)
        (Stage2State.s5 S5Phase.afterFreeParentB par)
    | _ => failStage2 83 (respErrCode ev)
  | S5Phase.afterFreeParentB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq par.bufTw)
        (Stage2State.s5 S5Phase.afterFreeTw par)
    | _ => failStage2 84 (respErrCode ev)
  | S5Phase.afterFreeTw =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq par.bufConst)
        (Stage2State.s5 S5Phase.afterFreeConst par)
    | _ => failStage2 85 (respErrCode ev)
  | S5Phase.afterFreeConst =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq par.progMont)
        (Stage2State.s5 S5Phase.afterDestroyMont par)
    | _ => failStage2 86 (respErrCode ev)
  | S5Phase.afterDestroyMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq par.progNtt)
        (Stage2State.s5 S5Phase.afterDestroyNtt par)
    | _ => failStage2 87 (respErrCode ev)
  | S5Phase.afterDestroyNtt =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.quitReq 0)
        (Stage2State.s5 S5Phase.afterQuit par)
    | _ => failStage2 88 (respErrCode ev)
  | S5Phase.afterQuit =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 805 1 0
        (Stage2State.s5 S5Phase.doneOk par)
    | _ => failStage2 89 (respErrCode ev)
  | S5Phase.doneOk =>
    GpuAction.exit 0

/-! ### Top-Level Dispatcher & Exported `:actor` Entrypoint -/

private def stage2Handler (st : Stage2State) (ev : GpuClientEvent) : GpuAction Stage2State :=
  match st with
  | Stage2State.s1 p bufA bufB bufRo =>
    handleS1 p bufA bufB bufRo ev
  | Stage2State.s2 p bufA bufB bigA bigB bigOut progAdd chunks readAcc =>
    handleS2 p bufA bufB bigA bigB bigOut progAdd chunks readAcc ev
  | Stage2State.s3 p par nttDir nttStage nttTmp =>
    handleS3 p par nttDir nttStage nttTmp ev
  | Stage2State.s4 p par subReq subResp subA subB subOut subProg =>
    handleS4 p par subReq subResp subA subB subOut subProg ev
  | Stage2State.s5 p par =>
    handleS5 p par ev
  | Stage2State.doneFail =>
    GpuAction.exit 1

/-- 100% pure-Ix Stage 2 GPU compute, multi-chunk streaming, 16-pt BabyBear NTT/INTT, and
sub-context isolation `:actor` entrypoint. -/
def ixGpuNttStep (st : GpuDriverState Stage2State) (ev : GpuActorEvent) :
    GpuActorStep (GpuDriverState Stage2State) :=
  runGpuActor initStage2State stage2Handler st ev

end IxGpuS2Mod
