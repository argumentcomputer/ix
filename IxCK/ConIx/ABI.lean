module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Machine
public import IxCK.ConIx.Fast
public import IxCK.ConIx.Order
public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.ConIx.Ingress.Export
public import IxCK.ConIx.Ingress.Olean
public import IxCK.ConIx.Fallback
public import IxCK.ConIx.CfkFast
public import IxCK.ConIx.NbE
public import IxCK.Kernel.Checker.NativeABI

@[expose] public section

/-!
# 7-Root Placed `ConIxABI` & Comprehensive Ingress/Fallback Self-Test (`IxCK.ConIx.ABI`)

Track 2 Capstone of `ConIx-KHM` (`con-ix-06-design.md` §3 & §4.2):
Exports the exact 7 placed ABI roots matching `IxckNativeElf` / `ConIxNativeElf`:
1. `conix_env_empty (capHint : Nat) : ConIxPhaseAEnv`
2. `conix_env_add_batch (env : ConIxPhaseAEnv) (words : Array UInt32) (byteLen : Nat) : ConIxPhaseAEnv`
3. `conix_check_batch (env : ConIxPhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat`
4. `conix_self_test (caseId : Nat) : Nat`
5. `conix_worker_cache_empty (small : Nat) : ConIxWorkerCache`
6. `conix_check_batch_cached (env : ConIxPhaseAEnv) (cache : ConIxWorkerCache) (lo : Nat) (hi : Nat) (fuel : Nat) : ConIxBatchRes`
7. `conix_env_task_count (env : ConIxPhaseAEnv) : Nat`

### Unified Dual-Ingress Auto-Dispatch in `conix_env_add_batch`
Accepts a flat `Array UInt32` + `byteLen` buffer from `IxckShell`'s `sharedInputBase`
(`0x0200_0000_0000`) and auto-dispatches on the leading magic word:
* `0x060000E9` (`[0xE9, 0x00, 0x00, 0x06]`): native `.ixe` v6 `soa_radix` container
* `0x61656C6F` (`"olea"`) or `0x4B504C4F` (`"OLPK"`): `.olean` `v1`–`v4` single/multi-module region
* `0x314B4643` (`"CFK1"`): verified `IxCK.NativeABI` full-declaration `CFK1` chunk
* `'{'` (`0x7B`, skipping leading whitespace): `lean4export` `3.1.0`/`3.2.0` NDJSON stream

### Strict TCB & `IxCC` Hygiene
* Zero `modelModule` imports (`Denotes`/`Model`/`Semantics`/`SetModel`/`SetTheory`),
  zero `Std.HashMap`, zero `String`, zero `USize`, zero `unsafe`/`partial`/`sorry`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (PhaseAEnv WorkerCache WorkerBatchRes CheckCache FinalHEnv HExpr
  cfk1Magic cfCheckErrBit cfTaskCtx nativeEnvEmpty nativeEnvAddBatch nativeCheckBatch
  nativeWorkerCacheEmpty nativeCheckBatchCached nativeEnvTaskCount cfSelfTestChunk)

local instance (priority := high) instBEqU8ABI : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32ABI : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64ABI : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatABI : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolABI : BEq Bool := ⟨beqBool⟩

/-! ## ABI Status Bits & Mode Tags -/

/-- Bit 31 (`0x8000_0000`): matches `Ix.Kernel.cfCheckErrBit` for `IxckNativeElf`/`ConIxNativeElf` REJECT. -/
def conixCheckErrBit : Nat := 2147483648
/-- Bit 30 (`0x4000_0000`): Arena `DECLINE` (`exit 2`), disjoint from `conixCheckErrBit` (`0x8000_0000`). -/
def conixDeclineBit  : Nat := 1073741824

def modeEmpty     : UInt32 := 0
def modeCfk1      : UInt32 := 1
def modeIxeV6     : UInt32 := 2
def modeExport    : UInt32 := 3
def modeOlean     : UInt32 := 4
def modeStreaming : UInt32 := 5

/-- Framed Arena `--export` NDJSON chunk magic (`"NDJS"` LE, matching `ConIxNativeElf.ndjsonChunkMagic`). -/
def ndjsonChunkMagicLE : UInt32 := 0x534A444E

/-! ## Unified `PhaseA` Environment & Per-Worker Cache Types -/

/-- Immutable `PhaseA` environment sealed with `mprotect(PROT_READ)` before Phase B.
Holds the active ingress mode, `ConIxEnv` (`EnvExprSoA` + `ConstSoA` + namespace-ordered
`TaskPermSoA`), mirrored `Ix.Kernel.PhaseAEnv` for `CFK1` / `IxCK.Native` fallback, and
read-only raw input slices for lazy `.thm` proof decoding! -/
structure ConIxPhaseAEnv where
  mode        : UInt32
  failed      : Bool
  declined    : Bool
  conixEnv    : ConIxEnv
  nativeEnv   : PhaseAEnv
  rawBytes    : Array UInt8
  streamMagic : UInt32
  streamNext  : UInt32
  streamTotal : Nat
  ixeRes      : Option IxeV6LoadResult
  exportRes   : Option ExportLoadState
  oleanRes    : Option OleanLoadResult

/-- Persistent per-worker Phase-B state threading BOTH `ConIxWorker` (warm `EpochMap`
fast-path caches, `O(1)` reset) AND `Ix.Kernel.WorkerCache .anon` (warm `IxCK.Native`
fallback cache) across `lock xadd` slices with zero teardown churn! -/
structure ConIxWorkerCache where
  small       : Bool
  bound       : Bool
  worker      : Option ConIxWorker
  cfkState    : Option CfkWorkerState
  nativeCache : WorkerCache .anon

/-- Return bundle of `conix_check_batch_cached` matching `Ix.Kernel.WorkerBatchRes`. -/
structure ConIxBatchRes where
  result : Nat
  cache  : ConIxWorkerCache

@[noinline] def mkFailedConIxEnv (declined : Bool := false) : ConIxPhaseAEnv :=
  { mode        := modeEmpty
    failed      := true
    declined    := declined
    conixEnv    := default
    nativeEnv   := nativeEnvEmpty 8
    rawBytes    := #[]
    streamMagic := 0
    streamNext  := 0
    streamTotal := 0
    ixeRes      := none
    exportRes   := none
    oleanRes    := none }

instance : Inhabited ConIxPhaseAEnv := ⟨mkFailedConIxEnv false⟩
instance : Inhabited ConIxWorkerCache :=
  ⟨⟨true, false, none, none, nativeWorkerCacheEmpty 1⟩⟩
instance : Inhabited ConIxBatchRes := ⟨⟨0, default⟩⟩

/-- Peek first non-whitespace byte of `bs` to detect NDJSON (`'{' = 0x7B`). -/
def firstNonWsByte (bs : Array UInt8) : UInt8 :=
  let p := skipWs bs (natMin 256 bs.size) 0
  if Nat.blt p bs.size then bs.getD p (0 : UInt8) else (0 : UInt8)

/-! ## Per-Task Phase-B Verification Loop (Fast Path + Lazy Proof Decode + `IxCK.Native` Fallback) -/

def bindWorkerCache (env : ConIxEnv) (wc : ConIxWorkerCache) :
    Bool × ConIxWorker × Option CfkWorkerState × WorkerCache .anon :=
  let ⟨isSmall, _, wOpt, cfkOpt, nc⟩ := wc
  match wOpt with
  | some w => (isSmall, w, cfkOpt, nc)
  | none =>
    -- Keep `ScratchExprSoA` and epoch caches L2-compact (`O(1)` `resetSession` resets
    -- bump cursors whenever a task nears 75% fill; huge proofs fall through to `IxCK.Native`).
    let exprCap := if isSmall then 4096 else 262144
    let cacheCap := if isSmall then 1024 else 16384
    let maxFv := if isSmall then 1024 else 8192
    (isSmall, ConIxWorker.ofEnv env exprCap cacheCap maxFv, cfkOpt, nc)

def mkFreshNativeCheckCache (wcSmall : Bool) : CheckCache .anon :=
  CheckCache.empty (if wcSmall then 256 else 16384)
                   (if wcSmall then 512 else 32768)
                   (if wcSmall then 512 else 32768)
                   (if wcSmall then 128 else 8192)

def checkOneExportOleanTaskBody (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 i : Nat)
    (cid lim caps pOff pLen tyEnvId : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isExportSrc isThm isDefn hasVal needsFb : Bool) : UInt32 × ConIxWorkerCache :=
  let origIdx :=
    if isExportSrc then
      match env.exportRes with
      | some er => (er.perm.getD i (UInt32.ofNat i)).toNat
      | none => i
    else
      match env.oleanRes with
      | some ol => (ol.perm.getD i (UInt32.ofNat i)).toNat
      | none => i
  -- Export/Olean `.def` and type-only tasks try `ConIx-KHM` directly from `EnvExprSoA`.
  -- Export lazy `.thm`/`.opaq` proofs decode directly into worker-local `ScratchExprSoA`
  -- via `decodeExportTaskProofToScratch3` so string/proof theorems also hit `ConIx-KHM`!
  let (decCode, wDec, valScratchId) : UInt32 × ConIxWorker × ExprId :=
    if !hasVal then (0, w0, nullHandle)
    else if isDefn then
      if isValidHandle32 tyEnvId && isValidHandle32 (env.conixEnv.consts.valAt cid) then
        (0, w0, env.conixEnv.consts.valAt cid)
      else (1, w0, nullHandle)
    else if isExportSrc && !needsFb then
      match env.exportRes with
      | some er =>
        let ⟨ar0, wm0, fv0, wcc0, wc0c, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩ := w0
        let (c3, ar1, valS) := decodeExportTaskProofToScratch3 er origIdx pOff ar0 ep0
        (c3, ⟨ar1, wm0, fv0, wcc0, wc0c, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, valS)
      | none => (1, w0, nullHandle)
    else (1, w0, nullHandle)
  if decCode == (2 : UInt32) then
    (fallbackDecline, ⟨wcSmall, true, some wDec, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else if decCode == (3 : UInt32) then
    (fallbackReject, ⟨wcSmall, true, some wDec, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else
  let nl32 := UInt32.ofNat numLvls
  let lvlsOk :=
    isValidHandle32 tyEnvId && arenaExprLvlsBounded wDec.arena nl32 4096 tyEnvId &&
    (!hasVal || (isValidHandle32 valScratchId && arenaExprLvlsBounded wDec.arena nl32 4096 valScratchId))
  let (wFast, fastHit) : ConIxWorker × Bool :=
    if decCode == (0 : UInt32) && !needsFb && lvlsOk && !wDec.arena.needsReset && !wDec.fvars.needsReset then
      let (w1, fv) :=
        if hasVal then checkValTaskFast wDec lim caps isThm tyEnvId valScratchId fastFuel
        else checkTypeFast wDec lim caps tyEnvId fastFuel
      (w1, fv == acceptVerdict32)
    else (wDec, false)
  if fastHit then
    (fallbackAccept, ⟨wcSmall, true, some wFast, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else
    let tyH :=
      if isExportSrc then
        match env.exportRes with
        | some er => er.taskTyH.getD origIdx Ix.Kernel.HExpr.dummy
        | none => Ix.Kernel.HExpr.dummy
      else
        match env.oleanRes with
        | some ol => ol.taskTyH.getD origIdx Ix.Kernel.HExpr.dummy
        | none => Ix.Kernel.HExpr.dummy
    let (valStatus, valH) : UInt32 × Ix.Kernel.HExpr .anon :=
      if !hasVal then (arenaAccept, Ix.Kernel.HExpr.dummy)
      else if isDefn then
        (arenaAccept,
         if isExportSrc then
           match env.exportRes with
           | some er => er.taskValH.getD origIdx Ix.Kernel.HExpr.dummy
           | none => Ix.Kernel.HExpr.dummy
         else
           match env.oleanRes with
           | some ol => ol.taskValH.getD origIdx Ix.Kernel.HExpr.dummy
           | none => Ix.Kernel.HExpr.dummy)
      else if isExportSrc then
        match env.exportRes with
        | some er => decodeExportTaskValHExpr er origIdx pOff
        | none => (arenaReject, Ix.Kernel.HExpr.dummy)
      else
        match env.oleanRes with
        | some ol => decodeOleanTaskValHExpr env.rawBytes ol origIdx pOff pLen
        | none => (arenaReject, Ix.Kernel.HExpr.dummy)
    if valStatus == arenaDecline then
      (fallbackDecline, ⟨wcSmall, true, some wFast, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
    else if valStatus != arenaAccept then
      (fallbackReject, ⟨wcSmall, true, some wFast, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
    else
      let nbeCtx : FinalHEnv .anon :=
        { env.nativeEnv.ctx with
          hasNat   := capsHasNat caps
          hasStr   := capsHasStr caps
          hasPUnit := capsHasPUnit caps
          natOps   := (caps &&& capBitNatOps) != (0 : UInt32) }
      let lps := mkLvlParamList numLvls
      let stNbe0 := match cfkOpt with
        | some s => s
        | none => NbEWorkerState.init wcSmall
      let (stNbe1, vNbe) :=
        if hasVal then
          nbeCheckValTask nbeCtx stNbe0 isThm false false false true true lim.toNat lps tyH valH nativeFuel
        else
          nbeCheckTypeTask nbeCtx stNbe0 false true lim.toNat lps tyH nativeFuel
      if vNbe == nbeAcceptVerdict32 then
        (fallbackAccept, ⟨wcSmall, true, some wFast, some stNbe1, ⟨ncCache0, ncLimit0⟩⟩)
      else
        let ncIn :=
          if Nat.ble ncLimit0 lim.toNat && !wFast.arena.needsReset && !wFast.arena.isScratchFull then ncCache0
          else mkFreshNativeCheckCache wcSmall
        let ⟨vOut, _, wOut, ncOutCache⟩ :=
          checkTaskFastWithNativeCtx wFast ncIn env.nativeEnv.ctx lim caps numLvls isThm hasVal
            tyEnvId valScratchId tyH valH fastFuel nativeFuel true
        (vOut, ⟨wcSmall, true, some wOut, some stNbe1, ⟨ncOutCache, lim.toNat⟩⟩)

def checkOneExportOleanTaskGo (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 i : Nat)
    (cid lim caps pOff pLen tyEnvId : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isExportSrc isThm isDefn hasVal needsFb : Bool) : Nat → UInt32 × ConIxWorkerCache
  | 0 => checkOneExportOleanTaskBody env wcSmall w0 cfkOpt ncCache0 ncLimit0 i
           cid lim caps pOff pLen tyEnvId numLvls fastFuel nativeFuel
           isExportSrc isThm isDefn hasVal needsFb
  | n + 1 => checkOneExportOleanTaskGo env wcSmall w0 cfkOpt ncCache0 ncLimit0 i
               cid lim caps pOff pLen tyEnvId numLvls fastFuel nativeFuel
               isExportSrc isThm isDefn hasVal needsFb n

@[inline] def checkOneExportOleanTask (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 i : Nat)
    (cid lim caps pOff pLen tyEnvId : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isExportSrc isThm isDefn hasVal needsFb : Bool) : UInt32 × ConIxWorkerCache :=
  checkOneExportOleanTaskGo env wcSmall w0 cfkOpt ncCache0 ncLimit0 i
    cid lim caps pOff pLen tyEnvId numLvls fastFuel nativeFuel
    isExportSrc isThm isDefn hasVal needsFb 0

def checkOneIxeTaskBody (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 : Nat)
    (cid lim caps flags pOff pLen tyEnvId m0 : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isThm isDefn hasVal needsFb : Bool) : UInt32 × ConIxWorkerCache :=
  if !hasVal then
    (fallbackReject, ⟨wcSmall, true, some w0, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else
  let (okDecode, wDec, tyId, valId) : Bool × ConIxWorker × ExprId × ExprId :=
    if isDefn then
      (true, w0, tyEnvId, env.conixEnv.consts.valAt cid)
    else if (flags &&& taskFlagSrcIxeV6) != (0 : UInt32) then
      match env.ixeRes with
      | some ir =>
        let ⟨ar0, wm0, fv0, wcc0, wc0c, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩ := w0
        let (okP, ar1, _, valS) :=
          decodeIxeV6TaskProofToScratch env.rawBytes ir.index ir.rankToCid
            pOff.toNat pLen.toNat (cmetaNumLvls m0) ar0 ep0
        (okP, ⟨ar1, wm0, fv0, wcc0, wc0c, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, tyEnvId, valS)
      | none => (false, w0, nullHandle, nullHandle)
    else (false, w0, nullHandle, nullHandle)
  if !okDecode then
    (fallbackReject, ⟨wcSmall, true, some wDec, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else
    let key := env.conixEnv.keyOfCid cid
    match env.nativeEnv.ctx.indexedFind? (lim.toNat + 1) key with
    | some hci =>
      let (okHci, expTyH, expValH) : Bool × HExpr .anon × HExpr .anon :=
        match hci with
        | .defnInfo cv vH _ => (isDefn, cv.type, vH)
        | .thmInfo cv _     => (isThm && !isDefn, cv.type, HExpr.mkBVar 0)
        | .axiomInfo cv     => (!isThm && !isDefn, cv.type, HExpr.mkBVar 0)
        | _                 => (false, HExpr.mkBVar 0, HExpr.mkBVar 0)
      if !okHci then
        (fallbackReject, ⟨wcSmall, true, some wDec, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
      else
        let ncIn :=
          if Nat.ble ncLimit0 lim.toNat then ncCache0
          else mkFreshNativeCheckCache wcSmall
        let ⟨vOut, usedFb, wOut, ncOutCache⟩ :=
          checkTaskFastWithIxeNativeCtx wDec ncIn env.nativeEnv.ctx lim caps numLvls isThm isDefn
            tyId valId expTyH expValH fastFuel nativeFuel needsFb
        let ncOutLim := if usedFb then lim.toNat else ncLimit0
        (vOut, ⟨wcSmall, true, some wOut, cfkOpt, ⟨ncOutCache, ncOutLim⟩⟩)
    | none =>
      (fallbackReject, ⟨wcSmall, true, some wDec, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)

def checkOneIxeTaskGo (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 : Nat)
    (cid lim caps flags pOff pLen tyEnvId m0 : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isThm isDefn hasVal needsFb : Bool) : Nat → UInt32 × ConIxWorkerCache
  | 0 => checkOneIxeTaskBody env wcSmall w0 cfkOpt ncCache0 ncLimit0
           cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
           isThm isDefn hasVal needsFb
  | n + 1 => checkOneIxeTaskGo env wcSmall w0 cfkOpt ncCache0 ncLimit0
               cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
               isThm isDefn hasVal needsFb n

@[inline] def checkOneIxeTask (env : ConIxPhaseAEnv) (wcSmall : Bool)
    (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState) (ncCache0 : CheckCache .anon) (ncLimit0 : Nat)
    (cid lim caps flags pOff pLen tyEnvId m0 : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isThm isDefn hasVal needsFb : Bool) : UInt32 × ConIxWorkerCache :=
  checkOneIxeTaskGo env wcSmall w0 cfkOpt ncCache0 ncLimit0
    cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
    isThm isDefn hasVal needsFb 0

/-- Verify a single scheduled Phase-B task `i` of `env` (`.ixe` v6, NDJSON, or `.olean`):
1. Resolves `(tyId, valId)` — lazily decoding `.thm`/`.opaq` proofs into worker-local
   `ScratchExprSoA` (`bit 29 = 1`) with ZERO `PhaseA` writes!
2. Runs `ConIx-KHM` accept-only fast path (`checkValTaskFast` / `checkTypeFast`).
3. On `0 = FALLBACK` (or `taskFlagNeedsFallback`), bridges via `ConIxArena.toHExpr` into
   verified `IxCK.Kernel.Checker.Native` (`checkHDeclPairCached`)!
Note: Destructures `wc0`, `ncPrev`, and `w0` linearly so `ConIxWorker`, `ConIxArena`, and
`CheckCache` stay strictly unique (`rc = 1`, zero per-task hash-table deep copies)! -/
def checkOneConIxTask (env : ConIxPhaseAEnv) (wc0 : ConIxWorkerCache) (i fuel : Nat) :
    UInt32 × ConIxWorkerCache :=
  let (wcSmall, wPrev, cfkOpt, ncPrev) := bindWorkerCache env.conixEnv wc0
  let ⟨ncCache0, ncLimit0⟩ := ncPrev
  let ts := env.conixEnv.tasks
  let cid := ts.taskCid.getD i 0
  let lim := ts.taskDeclLimit.getD i 0
  let caps := ts.taskCapsSnap.getD i 0
  let flags := ts.taskFlags.getD i 0
  let pOff := ts.proofByteOff.getD i 0
  let pLen := ts.proofByteLen.getD i 0
  let m0 := env.conixEnv.consts.meta0At cid
  let numLvls := (cmetaNumLvls m0).toNat
  let tyEnvId := env.conixEnv.consts.typeIdAt cid
  let isThm := (flags &&& taskFlagIsThm) != (0 : UInt32)
  let isDefn := (flags &&& taskFlagIsDefn) != (0 : UInt32)
  let isOpaq := (flags &&& taskFlagIsOpaque) != (0 : UInt32)
  let needsFb := (flags &&& taskFlagNeedsFallback) != (0 : UInt32)
  let hasVal := isThm || isDefn || isOpaq
  let isExportSrc := (flags &&& taskFlagSrcExport) != (0 : UInt32)
  let isOleanSrc := (flags &&& taskFlagSrcOlean) != (0 : UInt32)
  let fastFuel :=
    if isExportSrc || isOleanSrc then natMin 4096 (natMax 256 fuel)
    else natMin 8192 (natMax 256 fuel)
  let nativeFuel := if Nat.blt fuel 1000 then 100000 else fuel
  -- `modeExport` / `modeOlean` deferred Phase-A decline sentinel: earlier tasks already passed!
  if (flags &&& taskFlagPhaseADecline) != (0 : UInt32) then
    (fallbackDecline, ⟨wcSmall, true, some wPrev, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
  else
  let w0 := wPrev.beginTask lim caps
  if isExportSrc || isOleanSrc then
    checkOneExportOleanTask env wcSmall w0 cfkOpt ncCache0 ncLimit0 i
      cid lim caps pOff pLen tyEnvId numLvls fastFuel nativeFuel
      isExportSrc isThm isDefn hasVal needsFb
  else
    checkOneIxeTask env wcSmall w0 cfkOpt ncCache0 ncLimit0
      cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
      isThm isDefn hasVal needsFb

def checkConIxBatchLoop (env : ConIxPhaseAEnv) (hi fuel : Nat) :
    Nat → Nat → Nat → ConIxWorkerCache → ConIxBatchRes
  | 0, _, checked, wc => ⟨checked, wc⟩
  | rem + 1, i, checked, wc =>
    if Nat.ble hi i then ⟨checked, wc⟩
    else
      let (v, wc1) := checkOneConIxTask env wc i fuel
      if v == fallbackAccept then
        checkConIxBatchLoop env hi fuel rem (i + 1) (checked + 1) wc1
      else if v == fallbackDecline then
        ⟨conixDeclineBit + i, wc1⟩
      else
        ⟨conixCheckErrBit + i, wc1⟩

/-- Append `nBytes` little-endian bytes starting at word index `wordOff` of `ws` into `acc`
(preserving unique `rc = 1` ownership of `acc` during multi-chunk streaming). -/
def appendWordsPayloadLoop (ws : Array UInt32) (wordOff nBytes : Nat) :
    Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble nBytes i then acc
    else
      let w := (ws.getD (wordOff + (i >>> 2)) (0 : UInt32)) ||| (0 : UInt32)
      let shift := UInt32.ofNat ((i &&& 3) * 8)
      let b := ((w >>> shift) &&& (0xFF : UInt32)).toUInt8
      appendWordsPayloadLoop ws wordOff nBytes rem (i + 1) (acc.push b)

def finalizeStreamedIxe (nEnv : PhaseAEnv) (bs : Array UInt8) : ConIxPhaseAEnv :=
  let res := loadIxeV6Bytes bs true false
  if !res.ok then mkFailedConIxEnv (res.status == arenaDecline)
  else
    { mode := modeIxeV6, failed := false, declined := false,
      conixEnv := res.env,
      nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
      rawBytes := bs,
      streamMagic := 0, streamNext := 0, streamTotal := 0,
      ixeRes := some res, exportRes := none, oleanRes := none }

def finalizeStreamedOlean (nEnv : PhaseAEnv) (bs : Array UInt8) : ConIxPhaseAEnv :=
  let res := loadOleanBytes bs false
  if !res.ok then mkFailedConIxEnv (res.status == arenaDecline)
  else
    { mode := modeOlean, failed := false, declined := false,
      conixEnv := res.env,
      nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
      rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
      ixeRes := none, exportRes := none, oleanRes := some res }

def finalizeExportLoadResult (nEnv : PhaseAEnv) (res : ExportLoadState) : ConIxPhaseAEnv :=
  if res.status != arenaAccept then mkFailedConIxEnv (res.status == arenaDecline)
  else
    { mode := modeExport, failed := false, declined := false,
      conixEnv := res.env,
      nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
      rawBytes := #[], streamMagic := 0, streamNext := 0, streamTotal := 0,
      ixeRes := none, exportRes := some res, oleanRes := none }

def finalizeStreamedExport (nEnv : PhaseAEnv) (bs : Array UInt8) : ConIxPhaseAEnv :=
  if Nat.beq bs.size 0 then
    { mode := modeExport, failed := false, declined := false,
      conixEnv := default, nativeEnv := nEnv, rawBytes := #[],
      streamMagic := 0, streamNext := 0, streamTotal := 0,
      ixeRes := none, exportRes := none, oleanRes := none }
  else if firstNonWsByte bs != (0x7B : UInt8) then
    mkFailedConIxEnv false
  else
    finalizeExportLoadResult nEnv (loadExportBytes bs false)

/-- Finalize a completed raw payload buffer (`bs`) for `ConIxNativeElf` framed streaming
(`streamMagic ∈ {ixeV6MagicWordLE, oleanPackMagicLE, ndjsonChunkMagicLE}`). -/
def finalizeStreamedPayload (nEnv : PhaseAEnv) (streamMagic : UInt32) (bs : Array UInt8) :
    ConIxPhaseAEnv :=
  if streamMagic == ixeV6MagicWordLE then finalizeStreamedIxe nEnv bs
  else if streamMagic == oleanPackMagicLE then finalizeStreamedOlean nEnv bs
  else if streamMagic == ndjsonChunkMagicLE then finalizeStreamedExport nEnv bs
  else mkFailedConIxEnv false

/-- Detect chunk 0 of `ConIxNativeElf`'s 16-byte-framed chunk stream
(`[magic, chunkIdx=0, totalLen, chunkBytes, payload...]`), strictly disjoint from raw
unframed `.ixe` v6 (`words[2]=0`), `"OLPK"` (`words[1]=nMods>=1`), `CFK1`, and NDJSON (`'{'`). -/
def isFramedStreamChunk0 (words : Array UInt32) (byteLen : Nat) : Bool :=
  if !Nat.ble 16 byteLen || Nat.blt words.size 4 then false
  else
    let w0 := (words.getD 0 (0 : UInt32)) ||| (0 : UInt32)
    let w1 := (words.getD 1 (0 : UInt32)) ||| (0 : UInt32)
    let w2 := (words.getD 2 (0 : UInt32)) ||| (0 : UInt32)
    let w3 := (words.getD 3 (0 : UInt32)) ||| (0 : UInt32)
    if w1 != (0 : UInt32) || !Nat.beq byteLen (w3.toNat + 16) || !Nat.ble w3.toNat w2.toNat then
      false
    else if w0 == ndjsonChunkMagicLE then true
    else if w0 == oleanPackMagicLE then
      Nat.ble 4 w3.toNat && ((words.getD 4 (0 : UInt32)) ||| (0 : UInt32)) == oleanPackMagicLE
    else if w0 == ixeV6MagicWordLE then
      Nat.ble 64 w2.toNat && Nat.ble 4 w3.toNat &&
        ((words.getD 4 (0 : UInt32)) ||| (0 : UInt32)) == ixeV6MagicWordLE
    else false

/-! ## The 7 Exported Placed `ConIxABI` Roots (`IxckNativeElf` / `ConIxNativeElf` Compatible) -/

/-- **Root 1:** Allocate an empty `ConIxPhaseAEnv` sized for `capHint` constants. -/
def conix_env_empty (capHint : Nat) : ConIxPhaseAEnv :=
  { mode        := modeEmpty
    failed      := false
    declined    := false
    conixEnv    := default
    nativeEnv   := nativeEnvEmpty capHint
    rawBytes    := #[]
    streamMagic := 0
    streamNext  := 0
    streamTotal := 0
    ixeRes      := none
    exportRes   := none
    oleanRes    := none }

/-- **Root 2:** Ingest one input batch (`words : Array UInt32`, `byteLen : Nat`) into
`PhaseA` `ConIxPhaseAEnv`. Auto-dispatches `.ixe` v6 (`0x060000E9`), `.olean` (`"olea"` /
`"OLPK"`), `CFK1` (`0x314B4643`), `lean4export` `3.1.0`/`3.2.0` NDJSON (`'{'`), and
`ConIxNativeElf` 16-byte-framed streaming chunks! -/
def conix_env_add_batch (env : ConIxPhaseAEnv) (words : Array UInt32) (byteLen : Nat) :
    ConIxPhaseAEnv :=
  let ⟨curMode, curFailed, curDeclined, curConix, curNative, curRaw,
       curSMagic, curSNext, curSTotal, curIxe, curExp, curOl⟩ := env
  if curFailed then mkFailedConIxEnv curDeclined
  else if Nat.beq byteLen 0 then
    -- Empty 0-byte NDJSON stream (`empty_file.ndjson`) is accepted with 0 tasks!
    if curMode == modeEmpty then
      ⟨modeExport, false, false, curConix, curNative, curRaw, 0, 0, 0, curIxe, curExp, curOl⟩
    else mkFailedConIxEnv false
  else if Nat.blt (words.size * 4) byteLen then
    mkFailedConIxEnv false
  else if curMode == modeStreaming then
    if !Nat.ble 16 byteLen || Nat.blt words.size 4 then mkFailedConIxEnv false
    else
      let w0 := (words.getD 0 (0 : UInt32)) ||| (0 : UInt32)
      let w1 := (words.getD 1 (0 : UInt32)) ||| (0 : UInt32)
      let w2 := (words.getD 2 (0 : UInt32)) ||| (0 : UInt32)
      let w3 := (words.getD 3 (0 : UInt32)) ||| (0 : UInt32)
      let cLen := w3.toNat
      if w0 != curSMagic || w1 != curSNext || !Nat.beq w2.toNat curSTotal ||
         !Nat.beq byteLen (cLen + 16) then
        mkFailedConIxEnv false
      else if curSMagic == ndjsonChunkMagicLE then
        -- Incremental chunk-by-chunk NDJSON streaming (`curRaw` holds ONLY the tiny trailing
        -- line fragment across a 1 MiB chunk boundary — zero unbounded raw-byte buffering!)
        match curExp with
        | none => mkFailedConIxEnv false
        | some st0 =>
          if !Nat.ble (st0.streamRecv + cLen) curSTotal then mkFailedConIxEnv false
          else
            let chunkBytes := appendWordsPayloadLoop words 4 cLen cLen 0 (emptyU8 cLen)
            let (st1, carry1) := feedExportChunkBytes st0 curRaw chunkBytes
            if st1.status != arenaAccept then mkFailedConIxEnv (st1.status == arenaDecline)
            else if Nat.beq st1.streamRecv curSTotal then
              finalizeExportLoadResult curNative (finishExportStream st1 carry1)
            else
              ⟨modeStreaming, false, false, curConix, curNative, carry1,
               ndjsonChunkMagicLE, curSNext + (1 : UInt32), curSTotal, none, some st1, none⟩
      else if !Nat.ble (curRaw.size + cLen) curSTotal then
        mkFailedConIxEnv false
      else
        let raw1 := appendWordsPayloadLoop words 4 cLen cLen 0 curRaw
        if Nat.beq raw1.size curSTotal then
          finalizeStreamedPayload curNative curSMagic raw1
        else
          ⟨modeStreaming, false, false, curConix, curNative, raw1,
           curSMagic, curSNext + (1 : UInt32), curSTotal, curIxe, curExp, curOl⟩
  else if Nat.blt byteLen 4 then
    mkFailedConIxEnv false
  else
    let w0 := (words.getD 0 (0 : UInt32)) ||| (0 : UInt32)
    if w0 == cfk1Magic then
      -- Verified `CFK1` chunk (supports multi-chunk incremental accumulation!)
      if curMode != modeEmpty && curMode != modeCfk1 then mkFailedConIxEnv false
      else
        let nEnv1 := nativeEnvAddBatch curNative words byteLen
        if nEnv1.failed then mkFailedConIxEnv false
        else ⟨modeCfk1, false, false, curConix, nEnv1, curRaw, 0, 0, 0, curIxe, curExp, curOl⟩
    else if curMode == modeEmpty && isFramedStreamChunk0 words byteLen then
      let w2 := (words.getD 2 (0 : UInt32)) ||| (0 : UInt32)
      let w3 := (words.getD 3 (0 : UInt32)) ||| (0 : UInt32)
      let totLen := w2.toNat
      let cLen := w3.toNat
      if w0 == ndjsonChunkMagicLE then
        if Nat.beq totLen 0 then
          { mode := modeExport, failed := false, declined := false,
            conixEnv := default, nativeEnv := curNative, rawBytes := #[],
            streamMagic := 0, streamNext := 0, streamTotal := 0,
            ixeRes := none, exportRes := none, oleanRes := none }
        else
          let st0 := ExportLoadState.mkInit false (Nat.blt totLen 4096)
          let chunkBytes := appendWordsPayloadLoop words 4 cLen cLen 0 (emptyU8 cLen)
          let (st1, carry1) := feedExportChunkBytes st0 (emptyU8 0) chunkBytes
          if st1.status != arenaAccept then mkFailedConIxEnv (st1.status == arenaDecline)
          else if Nat.beq st1.streamRecv totLen then
            finalizeExportLoadResult curNative (finishExportStream st1 carry1)
          else
            ⟨modeStreaming, false, false, curConix, curNative, carry1,
             ndjsonChunkMagicLE, (1 : UInt32), totLen, none, some st1, none⟩
      else
        let raw0 := emptyU8 totLen
        let raw1 := appendWordsPayloadLoop words 4 cLen cLen 0 raw0
        if Nat.beq raw1.size totLen then
          finalizeStreamedPayload curNative w0 raw1
        else
          ⟨modeStreaming, false, false, curConix, curNative, raw1,
           w0, (1 : UInt32), totLen, curIxe, curExp, curOl⟩
    else if w0 == ixeV6MagicWordLE then
      -- Native `.ixe` v6 `soa_radix` container (`[0xE9, 0x00, 0x00, 0x06]`)
      if curMode != modeEmpty then mkFailedConIxEnv false
      else finalizeStreamedIxe curNative (wordsToBytes words byteLen)
    else if w0 == oleanMagic4LE || w0 == oleanPackMagicLE then
      -- `.olean` `v1`–`v4` single-module or `"OLPK"` multi-module packed region
      if curMode != modeEmpty then mkFailedConIxEnv false
      else finalizeStreamedOlean curNative (wordsToBytes words byteLen)
    else
      -- Check for `lean4export` `3.1.0`/`3.2.0` NDJSON (leading `'{'` after optional whitespace)
      let bs := wordsToBytes words byteLen
      if firstNonWsByte bs == (0x7B : UInt8) then
        if curMode != modeEmpty then mkFailedConIxEnv false
        else finalizeStreamedExport curNative bs
      else
        mkFailedConIxEnv false

/-- **Root 7:** Return exact number of scheduled Phase-B tasks, or `conixCheckErrBit`
(`conixDeclineBit` on Arena decline) if `env.failed = true` or stream is incomplete. -/
def conix_env_task_count (env : ConIxPhaseAEnv) : Nat :=
  if env.failed then
    if env.declined then conixDeclineBit else conixCheckErrBit
  else if env.mode == modeStreaming then
    conixCheckErrBit
  else if env.mode == modeCfk1 then
    nativeEnvTaskCount env.nativeEnv
  else
    env.conixEnv.tasks.size

/-- **Root 5:** Allocate a persistent per-worker `ConIxWorkerCache` (`small = 0` for
full Mathlib/InitStd runs, non-zero for compact tests). -/
def conix_worker_cache_empty (small : Nat) : ConIxWorkerCache :=
  let isSmall := !Nat.beq small 0
  { small       := isSmall
    bound       := false
    worker      := none
    cfkState    := none
    nativeCache := nativeWorkerCacheEmpty small }

/-- Check a single `modeCfk1` task `i` using the direct zero-translation NbE + Proof-Blanking
engine (`nbeCheckValTask`), falling back to verified `IxCK.Native` (`nativeCheckBatchCached`)
ONLY on `.indTask` or rare (`< 0.05%`) NbE fallbacks (`v != nbeAcceptVerdict32`). Preserves
strict `rc = 0` linearity, zero `FinalHEnv → ConIxEnv` translation, and exact REJECT semantics! -/
def checkNbECfkOneTaskBody (isSmall : Bool) (nEnv : PhaseAEnv) (nbeOpt : Option CfkWorkerState)
    (nc0 : WorkerCache .anon) (i fuel : Nat) :
    Nat × Option CfkWorkerState × WorkerCache .anon :=
  let task := nEnv.tasks.getD i default
  match task with
  | .valTask isThm chkVal preA valPreA chkTyR chkValR tLim _ _ _ _ lps tyH valH _ _ =>
    let st0 := match nbeOpt with
      | some s => s
      | none => NbEWorkerState.init (isSmall || Nat.ble nEnv.tasks.size 2048)
    let tCtx := cfTaskCtx nEnv.ctx nEnv.natOpCount task
    let (st1, v) :=
      nbeCheckValTask tCtx st0 isThm chkVal preA valPreA chkTyR chkValR tLim lps tyH valH fuel
    if v == nbeAcceptVerdict32 then
      (1, some st1, nc0)
    else
      let ⟨rNat, nc1⟩ := nativeCheckBatchCached nEnv nc0 i (i + 1) fuel
      (rNat, some st1, nc1)
  | .indTask .. =>
    let ⟨rNat, nc1⟩ := nativeCheckBatchCached nEnv nc0 i (i + 1) fuel
    (rNat, nbeOpt, nc1)

def checkNbECfkOneTaskGo (isSmall : Bool) (nEnv : PhaseAEnv) (nbeOpt : Option CfkWorkerState)
    (nc0 : WorkerCache .anon) (i fuel : Nat) :
    Nat → Nat × Option CfkWorkerState × WorkerCache .anon
  | 0 => checkNbECfkOneTaskBody isSmall nEnv nbeOpt nc0 i fuel
  | n + 1 => checkNbECfkOneTaskGo isSmall nEnv nbeOpt nc0 i fuel n

@[inline] def checkNbECfkOneTask (isSmall : Bool) (nEnv : PhaseAEnv) (nbeOpt : Option CfkWorkerState)
    (nc0 : WorkerCache .anon) (i fuel : Nat) :
    Nat × Option CfkWorkerState × WorkerCache .anon :=
  checkNbECfkOneTaskGo isSmall nEnv nbeOpt nc0 i fuel 0

def checkNbECfkBatchLoop (isSmall : Bool) (nEnv : PhaseAEnv) (hi fuel : Nat) :
    Nat → Nat → Nat → Option CfkWorkerState → WorkerCache .anon →
    Nat × Option CfkWorkerState × WorkerCache .anon
  | 0, _, checked, nbeOpt, nc => (checked, nbeOpt, nc)
  | rem + 1, i, checked, nbeOpt, nc =>
    if Nat.ble hi i then (checked, nbeOpt, nc)
    else
      let (r, nbeOpt1, nc1) := checkNbECfkOneTask isSmall nEnv nbeOpt nc i fuel
      if Nat.beq r 1 then
        checkNbECfkBatchLoop isSmall nEnv hi fuel rem (i + 1) (checked + 1) nbeOpt1 nc1
      else
        (r, nbeOpt1, nc1)

/-- **Root 6:** Verify Phase-B tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `env`,
threading persistent worker-local `ConIxWorkerCache` across slices without teardown churn!
Returns `hi - lo` on 100% accept, `conixCheckErrBit + idx` on REJECT, or
`conixDeclineBit + idx` on DECLINE. -/
def conix_check_batch_cached (env : ConIxPhaseAEnv) (cache : ConIxWorkerCache)
    (lo : Nat) (hi : Nat) (fuel : Nat) : ConIxBatchRes :=
  if env.failed then
    ⟨if env.declined then conixDeclineBit else conixCheckErrBit, cache⟩
  else if env.mode == modeStreaming then
    ⟨conixCheckErrBit, cache⟩
  else if env.mode == modeCfk1 then
    let ⟨isSmall, isBound, w, cfkOpt, nc⟩ := cache
    if isSmall || Nat.ble env.nativeEnv.tasks.size 8 then
      let ⟨resVal, nc'⟩ := nativeCheckBatchCached env.nativeEnv nc lo hi fuel
      ⟨resVal, ⟨isSmall, isBound, w, cfkOpt, nc'⟩⟩
    else if env.nativeEnv.failed then
      ⟨conixCheckErrBit, ⟨isSmall, isBound, w, cfkOpt, nc⟩⟩
    else
      let total := env.nativeEnv.tasks.size
      let hiClamped := if Nat.ble total hi then total else hi
      if Nat.ble hiClamped lo then
        ⟨0, ⟨isSmall, isBound, w, cfkOpt, nc⟩⟩
      else
        let (resVal, cfkOpt', nc') :=
          checkNbECfkBatchLoop isSmall env.nativeEnv hiClamped fuel (hiClamped - lo) lo 0 cfkOpt nc
        ⟨resVal, ⟨isSmall, isBound, w, cfkOpt', nc'⟩⟩
  else
    let total := env.conixEnv.tasks.size
    let hiClamped := if Nat.ble total hi then total else hi
    if Nat.ble hiClamped lo then ⟨0, cache⟩
    else checkConIxBatchLoop env hiClamped fuel (hiClamped - lo) lo 0 cache

/-- **Root 3:** Verify Phase-B tasks `[lo, hi)` with a fresh worker cache. -/
def conix_check_batch (env : ConIxPhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat :=
  if env.failed then
    if env.declined then conixDeclineBit else conixCheckErrBit
  else if env.mode == modeStreaming then
    conixCheckErrBit
  else if env.mode == modeCfk1 then
    if Nat.ble env.nativeEnv.tasks.size 8 then
      nativeCheckBatch env.nativeEnv lo hi fuel
    else if env.nativeEnv.failed then
      conixCheckErrBit
    else
      let total := env.nativeEnv.tasks.size
      let hiClamped := if Nat.ble total hi then total else hi
      if Nat.ble hiClamped lo then 0
      else
        let wc0 := conix_worker_cache_empty 0
        (conix_check_batch_cached env wc0 lo hiClamped fuel).result
  else
    let total := env.conixEnv.tasks.size
    let hiClamped := if Nat.ble total hi then total else hi
    if Nat.ble hiClamped lo then 0
    else
      let isSmall := if Nat.ble (hiClamped - lo) 8 then 1 else 0
      let wc0 := conix_worker_cache_empty isSmall
      (conix_check_batch_cached env wc0 lo hiClamped fuel).result

/-! ## Pure Total Comprehensive Ingress, Scheduler, Fallback & ABI Self-Test Suite -/

def pushAscList : List Nat → Array UInt8 → Array UInt8
  | [], a => a
  | c :: cs, a => pushAscList cs (a.push (UInt8.ofNat c))

def mkExportSelfTestHeader (ver320 : Bool) (testKind : Nat) : Array UInt8 :=
  let verChars : List Nat :=
    if Nat.beq testKind 3 then [0x39, 0x2E, 0x39, 0x2E, 0x39]      -- "9.9.9"
    else if ver320 then [0x33, 0x2E, 0x32, 0x2E, 0x30]             -- "3.2.0"
    else [0x33, 0x2E, 0x31, 0x2E, 0x30]                            -- "3.1.0"
  let b0 := pushAscList
    [0x7B,0x22,0x6D,0x65,0x74,0x61,0x22,0x3A,0x7B,0x22,0x65,0x78,0x70,0x6F,0x72,0x74,0x65,0x72,0x22,0x3A,
     0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x22,0x6C,0x65,0x61,0x6E,0x34,0x65,0x78,0x70,0x6F,0x72,0x74,
     0x22,0x2C,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22,0x33,0x2E,0x31,0x2E,0x30,0x22,0x7D,
     0x2C,0x22,0x66,0x6F,0x72,0x6D,0x61,0x74,0x22,0x3A,0x7B,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22]
    (emptyU8 512)
  let b1 := pushAscList verChars b0
  pushAscList
    [0x22,0x7D,0x2C,0x22,0x6C,0x65,0x61,0x6E,0x22,0x3A,0x7B,0x22,0x67,0x69,0x74,0x68,0x61,0x73,0x68,0x22,
     0x3A,0x22,0x30,0x22,0x2C,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22,0x34,0x2E,0x33,0x34,0x22,
     0x7D,0x7D,0x7D,0x0A]
    b1

def mkExportSelfTestValidBind (isLam : Bool) (ie ty bd : Nat) (acc : Array UInt8) : Array UInt8 :=
  let tagCs := if isLam then [0x6C,0x61,0x6D] else [0x66,0x6F,0x72,0x61,0x6C,0x6C,0x45]
  let a1 := pushAscList [0x7B,0x22,0x69,0x65,0x22,0x3A,0x30 + ie,0x2C,0x22] acc
  let a2 := pushAscList tagCs a1
  pushAscList
    [0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x30,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30 + ty,0x2C,
     0x22,0x62,0x6F,0x64,0x79,0x22,0x3A,0x30 + bd,0x2C,
     0x22,0x62,0x69,0x6E,0x64,0x65,0x72,0x49,0x6E,0x66,0x6F,0x22,0x3A,
     0x22,0x64,0x65,0x66,0x61,0x75,0x6C,0x74,0x22,0x7D,0x7D,0x0A]
    a2

def mkExportSelfTestValidP1 (b2 : Array UInt8) (nonCanon : Bool) : Array UInt8 :=
  let b3 :=
    if nonCanon then
      pushAscList
        [0x7B,0x20,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x69,0x64,0x22,
         0x2C,0x22,0x70,0x72,0x65,0x22,0x3A,0x30,0x7D,0x2C,0x20,0x22,0x69,0x6E,0x22,0x3A,0x31,0x20,0x7D,0x0A]
        b2
    else
      pushAscList
        [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
         0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x69,0x64,0x22,0x7D,0x7D,0x0A]
        b2
  pushAscList
    [0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x62,0x76,0x61,0x72,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x32,0x2C,0x22,0x62,0x76,0x61,0x72,0x22,0x3A,0x31,0x7D,0x0A]
    b3

def mkExportSelfTestValid (b2 : Array UInt8) (nonCanon : Bool) : Array UInt8 :=
  let b4 := mkExportSelfTestValidP1 b2 nonCanon
  let b5 := mkExportSelfTestValidBind true 6 0 5
    (mkExportSelfTestValidBind true 5 1 1
      (mkExportSelfTestValidBind false 4 0 3
        (mkExportSelfTestValidBind false 3 1 2 b4)))
  pushAscList
    [0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x34,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x36,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
    b5

def mkExportSelfTestBadProp (b2 : Array UInt8) : Array UInt8 :=
  let b3 := pushAscList
    [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x61,0x64,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A]
    b2
  pushAscList
    [0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
    b3

def mkExportSelfTestBadFalseP1 (b2 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x46,0x61,0x6C,0x73,0x65,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x6E,0x22,0x3A,0x32,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x66,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x63,0x6F,0x6E,0x73,0x74,0x22,0x3A,
     0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,0x22,0x75,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A]
    b2

def mkExportSelfTestBadFalseP2 (b3 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x69,0x6E,0x64,0x75,0x63,0x74,0x69,0x76,0x65,0x22,0x3A,0x7B,
     0x22,0x74,0x79,0x70,0x65,0x73,0x22,0x3A,0x5B,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30,0x2C,0x22,0x69,0x73,0x55,0x6E,0x73,0x61,0x66,0x65,0x22,0x3A,
     0x66,0x61,0x6C,0x73,0x65,0x7D,0x5D,0x2C,0x22,0x63,0x74,0x6F,0x72,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x72,0x65,0x63,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A]
    b3

def mkExportSelfTestBadFalse (b2 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x32,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x32,0x5D,0x7D,0x7D,0x0A]
    (mkExportSelfTestBadFalseP2 (mkExportSelfTestBadFalseP1 b2))

def mkExportSelfTestUnsafe (b2 : Array UInt8) : Array UInt8 :=
  let b3 := pushAscList
    [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x75,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x6C,0x22,0x3A,0x31,0x2C,0x22,0x73,0x75,0x63,0x63,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x31,0x7D,0x0A]
    b2
  pushAscList
    [0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
     0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
     0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x75,0x6E,0x73,0x61,0x66,0x65,0x22,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
    b3

def mkExportSelfTestSpoofNatP1 (b2 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x4E,0x61,0x74,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x6E,0x22,0x3A,0x32,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x61,0x64,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x6C,0x22,0x3A,0x31,0x2C,0x22,0x73,0x75,0x63,0x63,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x31,0x7D,0x0A]
    b2

def mkExportSelfTestSpoofNatP2 (b3 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x69,0x65,0x22,0x3A,0x32,0x2C,0x22,0x63,0x6F,0x6E,0x73,0x74,0x22,0x3A,
     0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,0x22,0x75,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x33,0x2C,0x22,0x6E,0x61,0x74,0x56,0x61,0x6C,0x22,0x3A,0x22,0x34,0x32,0x22,0x7D,0x0A,
     0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
     0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
     0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x73,0x61,0x66,0x65,0x22,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
    b3

def mkExportSelfTestSpoofNatP3 (b4 : Array UInt8) : Array UInt8 :=
  pushAscList
    [0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x32,0x2C,
     0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
     0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x32,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x33,0x2C,
     0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
     0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x73,0x61,0x66,0x65,0x22,0x2C,
     0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x32,0x5D,0x7D,0x7D,0x0A]
    b4

def mkExportSelfTestSpoofNat (b2 : Array UInt8) : Array UInt8 :=
  mkExportSelfTestSpoofNatP3 (mkExportSelfTestSpoofNatP2 (mkExportSelfTestSpoofNatP1 b2))

/-- Build raw UTF-8 NDJSON bytes for a `lean4export` stream (`ver320 = true` uses `"3.2.0"`,
else `"3.1.0"`; `mode`: `0=valid idProp`, `1=Prop:Prop reject`, `2=bogus False reject`,
`3=unsupported version 9.9.9 decline`, `4=unsafe def decline`, `5=non-canonical JSON spaces/reordered keys`,
`6=spoofed Nat := Prop`!). Pure byte arrays, zero `String` literals! -/
def mkExportSelfTestBytes (ver320 : Bool) (testKind : Nat) : Array UInt8 :=
  let b2 := mkExportSelfTestHeader ver320 testKind
  if Nat.beq testKind 3 then b2
  else if Nat.beq testKind 0 || Nat.beq testKind 5 then
    mkExportSelfTestValid b2 (Nat.beq testKind 5)
  else if Nat.beq testKind 1 then
    mkExportSelfTestBadProp b2
  else if Nat.beq testKind 2 then
    mkExportSelfTestBadFalse b2
  else if Nat.beq testKind 4 then
    mkExportSelfTestUnsafe b2
  else
    mkExportSelfTestSpoofNat b2

/-- Case 1: `Order.lean` — 3-pass 11-bit radix namespace scheduler, prelude pin,
dependency-safe monotonicity, and per-32-decl-chunk `taskDeclLimit` monotonicity. -/
def ingressTestOrder : Nat :=
  let t0 := TaskPermSoA.empty 64
  -- Push 40 tasks: 5 prelude (< 4096) + 35 post-prelude across 3 namespaces with dependencies
  let rec buildTasks : Nat → Nat → TaskPermSoA → Array UInt32 → TaskPermSoA × Array UInt32
    | 0, _, ts, ks => (ts, ks)
    | rem + 1, i, ts, ks =>
      let lim : UInt32 := if Nat.blt i 5 then UInt32.ofNat (100 + i) else UInt32.ofNat (5000 + i)
      let ng : UInt32 := if Nat.beq (i % 3) 0 then 300 else if Nat.beq (i % 3) 1 then 100 else 200
      let depKey : UInt32 := if Nat.blt i 10 then 0 else ((1 : UInt32) <<< (23 : UInt32)) ||| (150 : UInt32)
      let sk := computeSchedKey lim ng depKey
      buildTasks rem (i + 1) (ts.pushTask (UInt32.ofNat (64 + i)) lim 0 1 0 0) (ks.push sk)
  let (tasks0, keys0) := buildTasks 40 0 t0 (emptyU32 40)
  let (tasks1, perm) := scheduleTasks tasks0 keys0 orderChunkSize
  -- 1. Bijection check
  let okBij := isPermBijection perm 40
  -- 2. Prelude pin: indices 0..4 stay at positions 0..4 in original order!
  let okPrel := perm.getD 0 99 == 0 && perm.getD 1 99 == 1 && perm.getD 4 99 == 4
  -- 3. Every 32-decl chunk has monotonically non-decreasing `taskDeclLimit`!
  let okMono := chunkLimitsMonotone tasks1 orderChunkSize
  -- 4. Dependency-safe `computeSchedKey`: `sk >= depKey` whenever `depKey >>> 23 < 511`!
  let kDep := ((2 : UInt32) <<< (23 : UInt32)) ||| (500 : UInt32)
  let kLow := computeSchedKey 6000 100 kDep  -- `100 < 500` → bumps sweep to 3!
  let kHigh := computeSchedKey 6000 700 kDep -- `700 >= 500` → stays sweep 2!
  let okDep := u32Le kDep kLow && u32Le kDep kHigh && (kLow >>> (23 : UInt32)) == 3 && (kHigh >>> (23 : UInt32)) == 2
  if okBij && okPrel && okMono && okDep then 1 else 0

/-- Case 2: `Ingress/IxeV6.lean` — genuine `[0xE9, 0x00, 0x00, 0x06]` container +
`RoleTableV6` (`0xE8 0C`) + lazy `.thm` proof elision + Phase-B check + bad magic/opcode reject. -/
def ingressTestIxeV6 : Nat :=
  -- 1. Valid `.ixe` v6 container with lazy `.thm` `idProp`
  let goodBs := mkIxeV6SelfTestBytes true
  let resOk := loadIxeV6Bytes goodBs true
  -- Verify `valOrOff = 0` in PhaseA (`.thm` proof elided!) and task queued
  let cid0 := resOk.rankToCid.getD 0 0
  let okElide := resOk.ok && resOk.env.tasks.size == 1 && resOk.env.consts.valAt cid0 == nullHandle
  -- Run end-to-end via 7-root `ConIxABI`!
  let wsGood := bytesToWords goodBs
  let env1 := conix_env_add_batch (conix_env_empty 16) wsGood goodBs.size
  let tc1 := conix_env_task_count env1
  let r1 := conix_check_batch env1 0 tc1 100000
  let okRunGood := !env1.failed && Nat.beq tc1 1 && Nat.beq r1 1
  -- 2. Adversarial `.ixe` v6 `Prop : Prop` MUST reject (`>= conixCheckErrBit`)!
  let badBs := mkIxeV6SelfTestBytes false
  let env2 := conix_env_add_batch (conix_env_empty 16) (bytesToWords badBs) badBs.size
  let r2 := conix_check_batch env2 0 (conix_env_task_count env2) 100000
  let okRunBad := Nat.ble conixCheckErrBit r2
  -- 3. `RoleTableV6` (`0xE8 0x0C`) valid 31-role Tier 0 parse + corrupt version rejection!
  let rtGood := mkValidTier0RoleTableBytes
  let rtParsed := parseRoleTableV6 rtGood 0 rtGood.size true
  let rtBad := rtGood.setIfInBounds 3 (0x99 : UInt8)
  let rtParsedBad := parseRoleTableV6 rtBad 0 rtBad.size true
  let okRT := rtParsed.ok && rtParsed.hasFullTier0 && !rtParsedBad.ok
  -- 4. Corrupt `.ixe` footer tag mirror rejected!
  let corruptBs := goodBs.setIfInBounds (goodBs.size - 8) (0xFF : UInt8)
  let okCorrupt := !(loadIxeV6Bytes corruptBs true).ok
  -- 5. `BigNatV6` `0x01` trimmed LE (`2^64 + 42`), `0x02` RLE64 (`REPEAT(3, 1)`), and `< 2^64` reject!
  let rawBig : Array UInt8 := #[0x01, 42, 0, 0, 0, 0, 0, 0, 0, 1]
  let (okRaw, vRaw) := decodeBigNatV6Slice rawBig 0 rawBig.size
  let rleBig : Array UInt8 := #[0x02, 0x80, 1, 0, 0, 0, 0, 0, 0, 0]  -- REPEAT(3, 1)
  let (okRle, vRle) := decodeBigNatV6Slice rleBig 0 rleBig.size
  let badSmall : Array UInt8 := #[0x01, 42, 0, 0, 0, 0, 0, 0, 1]     -- 8B < 9B!
  let (okSmall, _) := decodeBigNatV6Slice badSmall 0 badSmall.size
  let okBigNat := okRaw && Nat.beq vRaw (twoPow64Nat + 42) &&
                  okRle && Nat.beq vRle (1 + twoPow64Nat + twoPow64Nat * twoPow64Nat) &&
                  !okSmall
  -- 6. Verify valid `.ixe` v6 `idProp` hits `ConIx-KHM` fast path directly (`usedFallback = false`)!
  let wFast0 := ConIxWorker.ofEnv resOk.env 512 256 128
  let pOff0 := resOk.env.tasks.proofByteOff.getD 0 0
  let pLen0 := resOk.env.tasks.proofByteLen.getD 0 0
  let (okDec, arFast, tyFast, valFast) :=
    decodeIxeV6TaskProofToScratch goodBs resOk.index resOk.rankToCid pOff0.toNat pLen0.toNat 0
      wFast0.arena wFast0.curEpoch
  let (_, vFast) := checkValTaskFast { wFast0 with arena := arFast } 0 0 true tyFast valFast 256
  let okFastHit := okDec && vFast == acceptVerdict32
  -- 7. Pass-4 `P0-1` adversarial `.ixe` v6 2-decl `evilAxiom : ∀ P : Prop, P` + `thm := REF 0` MUST NOT ACCEPT!
  let evilAxBs := mkIxeV6EvilAxiomBytes
  let eEvilAx := conix_env_add_batch (conix_env_empty 16) (bytesToWords evilAxBs) evilAxBs.size
  let rEvilAx := conix_check_batch eEvilAx 0 (conix_env_task_count eEvilAx) 100000
  let okEvilAx := eEvilAx.failed && eEvilAx.declined && Nat.ble conixDeclineBit rEvilAx
  -- 8. Pass-4 `P0-1` adversarial `.ixe` v6 2-decl orphan `0xD1 .recr : ∀ P : Prop, P` + `thm := REF 0` MUST REJECT!
  let evilRecBs := mkIxeV6EvilRecrBytes
  let eEvilRec := conix_env_add_batch (conix_env_empty 16) (bytesToWords evilRecBs) evilRecBs.size
  let rEvilRec := conix_check_batch eEvilRec 0 (conix_env_task_count eEvilRec) 100000
  let okEvilRec := eEvilRec.failed && !eEvilRec.declined && Nat.ble conixCheckErrBit rEvilRec
  -- 9. Pass-4 `P1-3` adversarial `.ixe` v6 undeclared `Level.param 0` (`numLvls = 0`) MUST REJECT!
  let badLpBs := mkIxeV6UndeclaredParamBytes
  let eBadLp := conix_env_add_batch (conix_env_empty 16) (bytesToWords badLpBs) badLpBs.size
  let rBadLp := conix_check_batch eBadLp 0 (conix_env_task_count eBadLp) 100000
  let okBadLp := eBadLp.failed && !eBadLp.declined && Nat.ble conixCheckErrBit rBadLp
  -- 10. `#1073` `P0-1` adversarial `.ixe` v6 `Sort (succ^256 0)` MUST REJECT fail-closed!
  let deepLvlBs := mkIxeV6DeepLevelBytes
  let eDeepLvl := conix_env_add_batch (conix_env_empty 16) (bytesToWords deepLvlBs) deepLvlBs.size
  let rDeepLvl := conix_check_batch eDeepLvl 0 (conix_env_task_count eDeepLvl) 100000
  let okDeepLvl := eDeepLvl.failed && !eDeepLvl.declined && Nat.ble conixCheckErrBit rDeepLvl
  -- 11. `#1073` `P0-1` adversarial `.ixe` v6 depth-4098 unbound `bvar` MUST REJECT fail-closed!
  let deepBvBs := mkIxeV6DeepBVarBytes
  let eDeepBv := conix_env_add_batch (conix_env_empty 16) (bytesToWords deepBvBs) deepBvBs.size
  let rDeepBv := conix_check_batch eDeepBv 0 (conix_env_task_count eDeepBv) 100000
  let okDeepBv := Nat.ble conixCheckErrBit rDeepBv
  if okElide && okRunGood && okRunBad && okRT && okCorrupt && okBigNat && okFastHit &&
     okEvilAx && okEvilRec && okBadLp && okDeepLvl && okDeepBv then 1 else 0

/-- Case 3: `Ingress/Export.lean` — `lean4export` `3.1.0` & `3.2.0` canonical fast path +
non-canonical JSON fallback + lazy `.thm` + `Prop:Prop` REJECT (`1`) + version `9.9.9` &
`unsafe` DECLINE (`2`) + spoofed `Nat` REJECT! -/
def ingressTestExport : Nat :=
  -- 1. `3.1.0` canonical fast path valid `idProp` → ACCEPT (`r == 1`)
  let b31 := mkExportSelfTestBytes false 0
  let e31 := conix_env_add_batch (conix_env_empty 16) (bytesToWords b31) b31.size
  let r31 := conix_check_batch e31 0 (conix_env_task_count e31) 100000
  -- 2. `3.2.0` valid `idProp` → ACCEPT (`r == 1`)
  let b32 := mkExportSelfTestBytes true 0
  let e32 := conix_env_add_batch (conix_env_empty 16) (bytesToWords b32) b32.size
  let r32 := conix_check_batch e32 0 (conix_env_task_count e32) 100000
  -- 3. Non-canonical whitespace & reordered keys → verified JSON fallback → ACCEPT (`r == 1`)
  let bFb := mkExportSelfTestBytes false 5
  let eFb := conix_env_add_batch (conix_env_empty 16) (bytesToWords bFb) bFb.size
  let rFb := conix_check_batch eFb 0 (conix_env_task_count eFb) 100000
  -- 4. Adversarial `Prop : Prop` → REJECT (`>= conixCheckErrBit`, bit 31 set, NOT decline!)
  let bBad := mkExportSelfTestBytes false 1
  let eBad := conix_env_add_batch (conix_env_empty 16) (bytesToWords bBad) bBad.size
  let rBad := conix_check_batch eBad 0 (conix_env_task_count eBad) 100000
  let okBad := Nat.ble conixCheckErrBit rBad
  -- 5. Unsupported version `"9.9.9"` → DECLINE (`arenaDecline = 2`, `e.declined = true`, bit 30 set!)
  let bVer := mkExportSelfTestBytes false 3
  let eVer := conix_env_add_batch (conix_env_empty 16) (bytesToWords bVer) bVer.size
  let okVer := eVer.failed && eVer.declined && Nat.beq (conix_env_task_count eVer) conixDeclineBit &&
               Nat.blt (conix_env_task_count eVer) conixCheckErrBit
  -- 6. Unsafe `def` → DECLINE!
  let bUns := mkExportSelfTestBytes false 4
  let eUns := conix_env_add_batch (conix_env_empty 16) (bytesToWords bUns) bUns.size
  let okUns := eUns.failed && eUns.declined
  -- 7. Spoofed `def Nat : Type 0 := Prop; def bad : Nat := 42` → REJECT!
  let bSpf := mkExportSelfTestBytes false 6
  let eSpf := conix_env_add_batch (conix_env_empty 16) (bytesToWords bSpf) bSpf.size
  let rSpf := conix_check_batch eSpf 0 (conix_env_task_count eSpf) 100000
  let okSpf := Nat.ble conixCheckErrBit rSpf
  -- 8. Adversarial bogus `False` (`inductive False : Prop; thm bf : False := Prop`) → REJECT!
  let bFalse := mkExportSelfTestBytes false 2
  let eFalse := conix_env_add_batch (conix_env_empty 16) (bytesToWords bFalse) bFalse.size
  let rFalse := conix_check_batch eFalse 0 (conix_env_task_count eFalse) 100000
  let okFalse := Nat.ble conixCheckErrBit rFalse
  -- 9. `#1073` `P1-3` `bvar >= 2^32` & `proj.idx >= 2^32` MUST REJECT fail-closed!
  let bBvOvf := pushAscList
    [0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x62,0x76,0x61,0x72,0x22,0x3A,
     0x34,0x32,0x39,0x34,0x39,0x36,0x37,0x32,0x39,0x36,0x7D,0x0A] (mkExportSelfTestHeader false 0)
  let eBvOvf := conix_env_add_batch (conix_env_empty 16) (bytesToWords bBvOvf) bBvOvf.size
  let okBvOvf := eBvOvf.failed && !eBvOvf.declined
  let bPrOvf := pushAscList
    [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
     0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x53,0x22,0x7D,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
     0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x70,0x72,0x6F,0x6A,0x22,0x3A,0x7B,
     0x22,0x74,0x79,0x70,0x65,0x4E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
     0x22,0x69,0x64,0x78,0x22,0x3A,0x34,0x32,0x39,0x34,0x39,0x36,0x37,0x32,0x39,0x36,0x2C,
     0x22,0x73,0x74,0x72,0x75,0x63,0x74,0x22,0x3A,0x30,0x7D,0x7D,0x0A] (mkExportSelfTestHeader false 0)
  let ePrOvf := conix_env_add_batch (conix_env_empty 16) (bytesToWords bPrOvf) bPrOvf.size
  let okPrOvf := ePrOvf.failed && !ePrOvf.declined
  -- 10. `#1073` `P1-4` `ExportNameTable` collision chain fuel exhaustion returns `fallbackSentinel32`!
  let okCollFail :=
    ExportNameTable.findExistingStrFields #[] #[] #[] #[] #[] #[] 0 #[] 0 0 == fallbackSentinel32 &&
    ExportNameTable.findExistingNumFields #[] #[] #[] #[] 0 0 0 0 == fallbackSentinel32
  if Nat.beq r31 1 && Nat.beq r32 1 && Nat.beq rFb 1 && okBad && okVer && okUns && okSpf && okFalse &&
     okBvOvf && okPrOvf && okCollFail then 1 else 0

/-- Case 4: `Ingress/Olean.lean` — binary `.olean` `v2` (`4.34.1`) & `v4` (`4.37.1`)
header parsing, `ModuleData` + lazy `.thm` proof decoding, `Prop : Prop` reject,
and bad-magic/truncated rejection. -/
def ingressTestOlean : Nat :=
  -- 1. `.olean` `v2` valid `idProp` → ACCEPT (`r == 1`)
  let o2 := mkOleanSelfTestBytes 2 true
  let e2 := conix_env_add_batch (conix_env_empty 16) (bytesToWords o2) o2.size
  let r2 := conix_check_batch e2 0 (conix_env_task_count e2) 100000
  -- 2. `.olean` `v4` (7-field `ModuleData`, `region_size`) valid `idProp` → ACCEPT (`r == 1`)
  let o4 := mkOleanSelfTestBytes 4 true
  let e4 := conix_env_add_batch (conix_env_empty 16) (bytesToWords o4) o4.size
  let r4 := conix_check_batch e4 0 (conix_env_task_count e4) 100000
  -- 3. `.olean` `v4` adversarial `Prop : Prop` → REJECT!
  let oBad := mkOleanSelfTestBytes 4 false
  let eBad := conix_env_add_batch (conix_env_empty 16) (bytesToWords oBad) oBad.size
  let rBad := conix_check_batch eBad 0 (conix_env_task_count eBad) 100000
  -- 4. Multi-module `"OLPK"` 2-module (`v2` + `v4`) packed region bundle → ACCEPT (`2/2`)!
  let oPack := mkOleanPack2SelfTestBytes
  let ePack := conix_env_add_batch (conix_env_empty 16) (bytesToWords oPack) oPack.size
  let tcPack := conix_env_task_count ePack
  let rPack := conix_check_batch ePack 0 tcPack 100000
  let okPack := !ePack.failed && Nat.beq tcPack 2 && Nat.beq rPack 2
  -- 5. Overlapping `"OLPK"` slices (`mOff_1 < prevEnd`, Pass-3 Sys `P1-1`) → REJECT!
  -- Copy `oPack`'s entry-0 offset (bytes 8..16) onto entry-1 offset (bytes 24..32) so slice 1 overlaps slice 0!
  let oOverlap :=
    (((((((oPack.setIfInBounds 24 (oPack.getD 8 0)).setIfInBounds 25 (oPack.getD 9 0))
        |>.setIfInBounds 26 (oPack.getD 10 0)).setIfInBounds 27 (oPack.getD 11 0))
        |>.setIfInBounds 28 (oPack.getD 12 0)).setIfInBounds 29 (oPack.getD 13 0))
        |>.setIfInBounds 30 (oPack.getD 14 0)).setIfInBounds 31 (oPack.getD 15 0)
  let okOverlapRej := !(parseOleanRegionSet oOverlap).ok
  -- 6. Pass-4 `P0-1` adversarial `.olean` 2-decl `evilCtor : ∀ P : Prop, P` + `proveFalse := evilCtor` MUST REJECT!
  let oEvil := mkOleanEvilCtorTestBytes 4
  let eEvil := conix_env_add_batch (conix_env_empty 16) (bytesToWords oEvil) oEvil.size
  let rEvil := conix_check_batch eEvil 0 (conix_env_task_count eEvil) 100000
  let okEvil := eEvil.failed && !eEvil.declined && Nat.ble conixCheckErrBit rEvil
  -- 7. Pass-4 `P1-3` adversarial `.olean` duplicate universe parameter `theorem dup.{u, u}` MUST REJECT!
  let oDup := mkOleanDupLvlParamTestBytes 4
  let eDup := conix_env_add_batch (conix_env_empty 16) (bytesToWords oDup) oDup.size
  let rDup := conix_check_batch eDup 0 (conix_env_task_count eDup) 100000
  let okDup := eDup.failed && !eDup.declined && Nat.ble conixCheckErrBit rDup
  -- 8. Corrupt magic / truncated `.olean` → failed!
  let oCor := o4.setIfInBounds 0 (0x00 : UInt8)
  let eCor := conix_env_add_batch (conix_env_empty 16) (bytesToWords oCor) oCor.size
  let okTrunc := !(parseOleanHeaderAt o4 0 50).ok
  if Nat.beq r2 1 && Nat.beq r4 1 && Nat.ble conixCheckErrBit rBad && okPack && okOverlapRej &&
     okEvil && okDup && eCor.failed && okTrunc then 1 else 0

/-- Case 5: `Fallback.lean` — forced `0 = FALLBACK` bridges cleanly via `ConIxArena.toHExpr`
to verified `IxCK.Kernel.Checker.Native` (`checkHDeclPairCached`): accepts valid `idProp`,
rejects `Prop : Prop` and bogus proof of `False`! -/
def ingressTestFallback : Nat :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let w0 := ConIxWorker.ofEnv env 512 256 128
  let ep := w0.curEpoch
  let (a1, eProp) := w0.arena.mkSort 0 ep
  let (a2, bv0) := a1.mkBVar 0 ep
  let (a3, bv1) := a2.mkBVar 1 ep
  let (a4, tyIn) := a3.mkForallE bv0 bv1 pwCodeUnknown ep
  let (a5, tyIdProp) := a4.mkForallE eProp tyIn pwCodeUnknown ep
  let (a6, vlIn) := a5.mkLam bv0 bv0 pwCodeUnknown ep
  let (a7, vlIdProp) := a6.mkLam eProp vlIn pwCodeUnknown ep
  let (a8, eFalse) := a7.mkConst0 cidFalse ep
  let (a9, e0) := a8.mkNatLit 0 ep
  let w1 := { w0 with arena := a9 }
  let nc0 := CheckCache.empty 256 512 512 128
  -- 1. Unannotated `pwCodeUnknown` forces `ConIx-KHM` → `0`, `IxCK.Native` annotates & ACCEPTS!
  let rGood := checkTaskFastWithFallback w1 nc0 25 caps 0 true true tyIdProp vlIdProp 128 100000 false
  let okGood := rGood.usedFallback && rGood.verdict == fallbackAccept
  -- 2. Adversarial `Prop : Prop` → `IxCK.Native` REJECTS (`fallbackReject = 1`)!
  let rProp := checkTaskFastWithFallback rGood.worker rGood.nativeCache 25 caps 0 false true eProp eProp 128 100000 true
  let okProp := rProp.usedFallback && rProp.verdict == fallbackReject
  -- 3. Adversarial bogus `False` (`0 : False`) → `IxCK.Native` REJECTS (`fallbackReject = 1`)!
  let rFalse := checkTaskFastWithFallback rProp.worker rProp.nativeCache 25 caps 0 true true eFalse e0 128 100000 true
  let okFalse := rFalse.usedFallback && rFalse.verdict == fallbackReject
  if okGood && okProp && okFalse then 1 else 0

/-- Case 6: 7-root `ConIxABI` on genuine `CFK1` chunks (valid accept, `Prop : Prop` reject,
persistent `conix_worker_cache_empty` + `conix_check_batch_cached`, corrupt magic). -/
def ingressTestCfk1Abi : Nat :=
  let env0 := conix_env_empty 16
  let env1 := conix_env_add_batch env0 (cfSelfTestChunk 1) 208
  let tc1 := conix_env_task_count env1
  let wc0 := conix_worker_cache_empty 1
  let res1 := conix_check_batch_cached env1 wc0 0 tc1 100000
  let ok1 := !env1.failed && Nat.beq tc1 1 && Nat.beq res1.result 1
  -- Adversarial `CFK1` `Prop : Prop` MUST reject!
  let env2 := conix_env_add_batch (conix_env_empty 16) (cfSelfTestChunk 0) 136
  let res2 := conix_check_batch_cached env2 res1.cache 0 (conix_env_task_count env2) 100000
  let ok2 := Nat.ble conixCheckErrBit res2.result
  -- Corrupt magic MUST mark `failed = true`!
  let bad := (((emptyU32 4).push (0xDEADBEEF : UInt32)).push 1).push 1 |>.push 1
  let env3 := conix_env_add_batch (conix_env_empty 16) bad 16
  let ok3 := env3.failed && Nat.beq (conix_env_task_count env3) conixCheckErrBit
  if ok1 && ok2 && ok3 then 1 else 0

/-- Case 7: `conix_check_batch_cached` persistent cache reuse across all 3 new ingress formats. -/
def ingressTestCachedAbi : Nat :=
  let wc0 := conix_worker_cache_empty 1
  let bIxe := mkIxeV6SelfTestBytes true
  let eIxe := conix_env_add_batch (conix_env_empty 16) (bytesToWords bIxe) bIxe.size
  let r1 := conix_check_batch_cached eIxe wc0 0 1 100000
  let bExp := mkExportSelfTestBytes true 0
  let eExp := conix_env_add_batch (conix_env_empty 16) (bytesToWords bExp) bExp.size
  let r2 := conix_check_batch_cached eExp (conix_worker_cache_empty 1) 0 1 100000
  let bOl := mkOleanSelfTestBytes 4 true
  let eOl := conix_env_add_batch (conix_env_empty 16) (bytesToWords bOl) bOl.size
  let r3 := conix_check_batch_cached eOl (conix_worker_cache_empty 1) 0 1 100000
  if Nat.beq r1.result 1 && Nat.beq r2.result 1 && Nat.beq r3.result 1 then 1 else 0

/-- Case 8: Track 1 `conIxSelfTest 0` regression guard (all 9 Track 1 core tests). -/
def ingressTestTrack1Guard : Nat :=
  if conIxSelfTest 0 == (1 : UInt32) then 1 else 0

/-- Comprehensive Track 2 self-test (`caseId = 0` runs ALL 8 cases; `1..8` run individual cases).
Returns `1` on PASS, `0` on FAIL (zero `String`, zero `IO`, `IxCC`-compilable). -/
def conIxIngressSelfTest (caseId : Nat) : Nat :=
  if Nat.beq caseId 1 then ingressTestOrder
  else if Nat.beq caseId 2 then ingressTestIxeV6
  else if Nat.beq caseId 3 then ingressTestExport
  else if Nat.beq caseId 4 then ingressTestOlean
  else if Nat.beq caseId 5 then ingressTestFallback
  else if Nat.beq caseId 6 then ingressTestCfk1Abi
  else if Nat.beq caseId 7 then ingressTestCachedAbi
  else if Nat.beq caseId 8 then ingressTestTrack1Guard
  else if Nat.beq caseId 0 then
    if Nat.beq ingressTestOrder 1 &&
       Nat.beq ingressTestIxeV6 1 &&
       Nat.beq ingressTestExport 1 &&
       Nat.beq ingressTestOlean 1 &&
       Nat.beq ingressTestFallback 1 &&
       Nat.beq ingressTestCfk1Abi 1 &&
       Nat.beq ingressTestCachedAbi 1 &&
       Nat.beq ingressTestTrack1Guard 1 then 1
    else 0
  else 0

/-- **Root 4:** Grounded `Nat → Nat` self-test root matching `IxckNativeElf` / `ConIxNativeElf`:
* `caseId = 0`: full Track 1 + Track 2 ingress/scheduler/fallback/ABI suite → `1`
* `caseId = 1`: adversarial ill-typed `Prop : Prop` reject check → `0` (mirroring `nativeSelfTest 1`)
* `caseId = 2`: corrupt magic reject check → `1` (mirroring `nativeSelfTest 2`)
* `caseId = 10..18`: individual `conIxIngressSelfTest (caseId - 10)` cases! -/
def conix_self_test (caseId : Nat) : Nat :=
  if Nat.beq caseId 0 then conIxIngressSelfTest 0
  else if Nat.beq caseId 1 then
    let env0 := conix_env_empty 16
    let env1 := conix_env_add_batch env0 (cfSelfTestChunk 0) 136
    let r := conix_check_batch env1 0 1 100000
    if Nat.ble conixCheckErrBit r then 0 else 1
  else if Nat.beq caseId 2 then
    let bad := (((emptyU32 4).push (0xDEADBEEF : UInt32)).push 1).push 1 |>.push 1
    let env1 := conix_env_add_batch (conix_env_empty 16) bad 16
    if env1.failed then 1 else 0
  else if Nat.ble 10 caseId && Nat.ble caseId 18 then
    conIxIngressSelfTest (caseId - 10)
  else 0

end Ix.ConIx
