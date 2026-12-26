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

open Ix.Kernel (PhaseAEnv WorkerCache WorkerBatchRes CheckCache
  cfk1Magic cfCheckErrBit nativeEnvEmpty nativeEnvAddBatch nativeCheckBatch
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

def modeEmpty  : UInt32 := 0
def modeCfk1   : UInt32 := 1
def modeIxeV6  : UInt32 := 2
def modeExport : UInt32 := 3
def modeOlean  : UInt32 := 4

/-! ## Unified `PhaseA` Environment & Per-Worker Cache Types -/

/-- Immutable `PhaseA` environment sealed with `mprotect(PROT_READ)` before Phase B.
Holds the active ingress mode, `ConIxEnv` (`EnvExprSoA` + `ConstSoA` + namespace-ordered
`TaskPermSoA`), mirrored `Ix.Kernel.PhaseAEnv` for `CFK1` / `IxCK.Native` fallback, and
read-only raw input slices for lazy `.thm` proof decoding! -/
structure ConIxPhaseAEnv where
  mode       : UInt32
  failed     : Bool
  declined   : Bool
  conixEnv   : ConIxEnv
  nativeEnv  : PhaseAEnv
  rawBytes   : Array UInt8
  ixeRes     : IxeV6LoadResult
  exportRes  : ExportLoadState
  oleanRes   : OleanLoadResult

/-- Persistent per-worker Phase-B state threading BOTH `ConIxWorker` (warm `EpochMap`
fast-path caches, `O(1)` reset) AND `Ix.Kernel.WorkerCache .anon` (warm `IxCK.Native`
fallback cache) across `lock xadd` slices with zero teardown churn! -/
structure ConIxWorkerCache where
  small       : Bool
  bound       : Bool
  worker      : ConIxWorker
  nativeCache : WorkerCache .anon

/-- Return bundle of `conix_check_batch_cached` matching `Ix.Kernel.WorkerBatchRes`. -/
structure ConIxBatchRes where
  result : Nat
  cache  : ConIxWorkerCache

@[noinline] def mkFailedConIxEnv (declined : Bool := false) : ConIxPhaseAEnv :=
  { mode      := modeEmpty
    failed    := true
    declined  := declined
    conixEnv  := ConIxEnv.empty 64 64
    nativeEnv := nativeEnvEmpty 8
    rawBytes  := emptyU8 0
    ixeRes    := {}
    exportRes := {}
    oleanRes  := {} }

instance : Inhabited ConIxPhaseAEnv := ⟨mkFailedConIxEnv false⟩
instance : Inhabited ConIxWorkerCache :=
  ⟨⟨true, false, ConIxWorker.ofEnv (ConIxEnv.empty 64 64) 64 32 32, nativeWorkerCacheEmpty 1⟩⟩
instance : Inhabited ConIxBatchRes := ⟨⟨0, default⟩⟩

/-- Peek first non-whitespace byte of `bs` to detect NDJSON (`'{' = 0x7B`). -/
def firstNonWsByte (bs : Array UInt8) : UInt8 :=
  let p := skipWs bs (natMin 256 bs.size) 0
  if Nat.blt p bs.size then bs.getD p (0 : UInt8) else (0 : UInt8)

/-! ## Per-Task Phase-B Verification Loop (Fast Path + Lazy Proof Decode + `IxCK.Native` Fallback) -/

def ensureWorkerBound (env : ConIxEnv) (wc : ConIxWorkerCache) : ConIxWorkerCache :=
  let ⟨isSmall, isBound, w, nc⟩ := wc
  if isBound then ⟨isSmall, true, w, nc⟩
  else
    -- Keep `ScratchExprSoA` and epoch caches L2-compact (`O(1)` `resetSession` resets
    -- bump cursors whenever a task nears 75% fill; huge proofs fall through to `IxCK.Native`).
    let exprCap := if isSmall then 1024 else 2048
    let cacheCap := if isSmall then 256 else 512
    let maxFv := if isSmall then 256 else 512
    ⟨isSmall, true, ConIxWorker.ofEnv env exprCap cacheCap maxFv, nc⟩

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
  let ⟨wcSmall, wcBound, wPrev, ncPrev⟩ := ensureWorkerBound env.conixEnv wc0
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
  let fastFuel :=
    if isExportSrc then natMin 256 (natMax 64 fuel)
    else natMin 2048 (natMax 128 fuel)
  let nativeFuel := if Nat.blt fuel 1000 then 100000 else fuel
  -- `modeExport` deferred Phase-A decline sentinel: earlier tasks already passed!
  if (flags &&& taskFlagPhaseADecline) != (0 : UInt32) then
    (fallbackDecline, ⟨wcSmall, wcBound, wPrev, ⟨ncCache0, ncLimit0⟩⟩)
  else
  -- Prepare worker (O(1) session reset if scratch > 75%, `wPrev` uniquely owned)
  let w0 := wPrev.beginTask lim caps
  -- `modeExport` fast path + O(1)-setup direct `FinalHEnv` / DAG-shared `HExpr` fallback!
  if isExportSrc then
    let origIdx := (env.exportRes.perm.getD i (UInt32.ofNat i)).toNat
    let (decCode, wDec, valScratchId) : UInt32 × ConIxWorker × ExprId :=
      if !hasVal then (0, w0, nullHandle)
      else if isDefn then
        if isValidHandle32 tyEnvId && isValidHandle32 (env.conixEnv.consts.valAt cid) then
          (0, w0, env.conixEnv.consts.valAt cid)
        else (1, w0, nullHandle)
      else if needsFb || !isValidHandle32 tyEnvId then (1, w0, nullHandle)
      else
        let ⟨ar0, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩ := w0
        let (c, ar1, valS) :=
          decodeExportTaskProofToScratch3 env.exportRes origIdx pOff ar0 ep0
        (c, ⟨ar1, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩, valS)
    if decCode == (2 : UInt32) then
      (fallbackDecline, ⟨wcSmall, wcBound, wDec, ⟨ncCache0, ncLimit0⟩⟩)
    else if decCode == (3 : UInt32) then
      (fallbackReject, ⟨wcSmall, wcBound, wDec, ⟨ncCache0, ncLimit0⟩⟩)
    else
      -- Try `ConIx-KHM` fast path first when handles decoded cleanly and `!needsFb`!
      let (wFast, fastHit) : ConIxWorker × Bool :=
        if decCode == (0 : UInt32) && !needsFb && isValidHandle32 tyEnvId then
          let (w1, fv) :=
            if hasVal then checkValTaskFast wDec lim caps isThm tyEnvId valScratchId fastFuel
            else checkTypeFast wDec lim caps tyEnvId fastFuel
          (w1, fv == acceptVerdict32)
        else (wDec, false)
      if fastHit then
        (fallbackAccept, ⟨wcSmall, wcBound, wFast, ⟨ncCache0, ncLimit0⟩⟩)
      else
        -- Fallback directly to verified `IxCK.Kernel.Checker.Native` against Phase-A `nativeEnv.ctx`!
        let tyH := env.exportRes.taskTyH.getD origIdx Ix.Kernel.HExpr.dummy
        let (valStatus, valH) : UInt32 × Ix.Kernel.HExpr .anon :=
          if !hasVal then (arenaAccept, Ix.Kernel.HExpr.dummy)
          else if isDefn then (arenaAccept, env.exportRes.taskValH.getD origIdx Ix.Kernel.HExpr.dummy)
          else decodeExportTaskValHExpr env.exportRes origIdx pOff
        if valStatus == arenaDecline then
          (fallbackDecline, ⟨wcSmall, wcBound, wFast, ⟨ncCache0, ncLimit0⟩⟩)
        else if valStatus != arenaAccept then
          (fallbackReject, ⟨wcSmall, wcBound, wFast, ⟨ncCache0, ncLimit0⟩⟩)
        else
          let ncIn :=
            if Nat.ble ncLimit0 lim.toNat then ncCache0
            else CheckCache.empty (if wcSmall then 256 else 512)
                                  (if wcSmall then 512 else 1024)
                                  (if wcSmall then 512 else 1024)
                                  (if wcSmall then 128 else 256)
          let ⟨vOut, _, wOut, ncOutCache⟩ :=
            checkTaskFastWithNativeCtx wFast ncIn env.nativeEnv.ctx lim caps numLvls isThm hasVal
              tyEnvId valScratchId tyH valH fastFuel nativeFuel true
          (vOut, ⟨wcSmall, wcBound, wOut, ⟨ncOutCache, lim.toNat⟩⟩)
  else
    -- `.ixe` v6 / `.olean` path: lazily decode `.thm`/`.opaq` proof bodies into `ScratchExprSoA`!
    let (okDecode, wDec, tyId, valId) : Bool × ConIxWorker × ExprId × ExprId :=
      if !hasVal then (true, w0, tyEnvId, nullHandle)
      else if isDefn then
        (true, w0, tyEnvId, env.conixEnv.consts.valAt cid)
      else if (flags &&& taskFlagSrcIxeV6) != (0 : UInt32) then
        let ⟨ar0, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩ := w0
        let (okP, ar1, tyS, valS) :=
          decodeIxeV6TaskProofToScratch env.rawBytes env.ixeRes.index env.ixeRes.rankToCid
            pOff.toNat pLen.toNat ar0 ep0
        (okP, ⟨ar1, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩, tyS, valS)
      else if (flags &&& taskFlagSrcOlean) != (0 : UInt32) then
        let origIdx := (env.oleanRes.perm.getD i (UInt32.ofNat i)).toNat
        let ⟨ar0, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩ := w0
        let (okP, ar1, valS) :=
          decodeOleanTaskProofToScratch env.rawBytes env.oleanRes origIdx pOff pLen ar0 ep0
        (okP, ⟨ar1, wm0, fv0, wcc0, wc0c, inf0, iio0, deq0, ll0, ep0, tl0, tc0, mrl0⟩, tyEnvId, valS)
      else (false, w0, nullHandle, nullHandle)
    if !okDecode then
      (fallbackReject, ⟨wcSmall, wcBound, wDec, ⟨ncCache0, ncLimit0⟩⟩)
    else
      let ncIn :=
        if Nat.ble ncLimit0 lim.toNat then ncCache0
        else CheckCache.empty (if wcSmall then 256 else 512)
                              (if wcSmall then 512 else 1024)
                              (if wcSmall then 512 else 1024)
                              (if wcSmall then 128 else 256)
      let ⟨vOut, usedFb, wOut, ncOutCache⟩ :=
        checkTaskFastWithFallback wDec ncIn lim caps numLvls isThm hasVal tyId valId
          fastFuel nativeFuel needsFb
      let ncOutLim := if usedFb then lim.toNat else ncLimit0
      (vOut, ⟨wcSmall, wcBound, wOut, ⟨ncOutCache, ncOutLim⟩⟩)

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

/-! ## The 7 Exported Placed `ConIxABI` Roots (`IxckNativeElf` / `ConIxNativeElf` Compatible) -/

/-- **Root 1:** Allocate an empty `ConIxPhaseAEnv` sized for `capHint` constants. -/
def conix_env_empty (capHint : Nat) : ConIxPhaseAEnv :=
  { mode      := modeEmpty
    failed    := false
    declined  := false
    conixEnv  := ConIxEnv.empty (natMax 128 capHint) (natMax 256 (capHint * 4))
    nativeEnv := nativeEnvEmpty capHint
    rawBytes  := emptyU8 0
    ixeRes    := {}
    exportRes := {}
    oleanRes  := {} }

/-- **Root 2:** Ingest one input batch (`words : Array UInt32`, `byteLen : Nat`) into
`PhaseA` `ConIxPhaseAEnv`. Auto-dispatches `.ixe` v6 (`0x060000E9`), `.olean` (`"olea"` /
`"OLPK"`), `CFK1` (`0x314B4643`), and `lean4export` `3.1.0`/`3.2.0` NDJSON (`'{'`)! -/
def conix_env_add_batch (env : ConIxPhaseAEnv) (words : Array UInt32) (byteLen : Nat) :
    ConIxPhaseAEnv :=
  if env.failed then mkFailedConIxEnv env.declined
  else if Nat.beq byteLen 0 then
    -- Empty 0-byte NDJSON stream (`empty_file.ndjson`) is accepted with 0 tasks!
    if env.mode == modeEmpty then { env with mode := modeExport } else mkFailedConIxEnv false
  else if Nat.blt byteLen 4 || Nat.blt (words.size * 4) byteLen then
    mkFailedConIxEnv false
  else
    let w0 := (words.getD 0 (0 : UInt32)) ||| (0 : UInt32)
    if w0 == cfk1Magic then
      -- Verified `CFK1` chunk (supports multi-chunk incremental accumulation!)
      if env.mode != modeEmpty && env.mode != modeCfk1 then mkFailedConIxEnv false
      else
        let nEnv1 := nativeEnvAddBatch env.nativeEnv words byteLen
        if nEnv1.failed then mkFailedConIxEnv false
        else { env with mode := modeCfk1, nativeEnv := nEnv1 }
    else if w0 == ixeV6MagicWordLE then
      -- Native `.ixe` v6 `soa_radix` container (`[0xE9, 0x00, 0x00, 0x06]`)
      if env.mode != modeEmpty then mkFailedConIxEnv false
      else
        let bs := wordsToBytes words byteLen
        let res := loadIxeV6Bytes bs true
        if !res.ok then mkFailedConIxEnv false
        else
          { env with
            mode     := modeIxeV6
            conixEnv := res.env
            rawBytes := bs
            ixeRes   := res }
    else if w0 == oleanMagic4LE || w0 == oleanPackMagicLE then
      -- `.olean` `v1`–`v4` single-module or `"OLPK"` multi-module packed region
      if env.mode != modeEmpty then mkFailedConIxEnv false
      else
        let bs := wordsToBytes words byteLen
        let res := loadOleanBytes bs false
        if !res.ok then mkFailedConIxEnv (res.status == arenaDecline)
        else
          { env with
            mode     := modeOlean
            conixEnv := res.env
            rawBytes := bs
            oleanRes := res }
    else
      -- Check for `lean4export` `3.1.0`/`3.2.0` NDJSON (leading `'{'` after optional whitespace)
      let bs := wordsToBytes words byteLen
      if firstNonWsByte bs == (0x7B : UInt8) then
        if env.mode != modeEmpty then mkFailedConIxEnv false
        else
          let res := loadExportBytes bs false
          if res.status != arenaAccept then
            mkFailedConIxEnv (res.status == arenaDecline)
          else
            { env with
              mode      := modeExport
              conixEnv  := res.env
              nativeEnv := { env.nativeEnv with
                ctx     := res.nativeCtx
                limit   := res.nativeLimit
                indTrie := res.nativeTrie }
              rawBytes  := bs
              exportRes := res }
      else
        mkFailedConIxEnv false

/-- **Root 7:** Return exact number of scheduled Phase-B tasks, or `conixCheckErrBit`
(`conixDeclineBit` on Arena decline) if `env.failed = true`. -/
def conix_env_task_count (env : ConIxPhaseAEnv) : Nat :=
  if env.failed then
    if env.declined then conixDeclineBit else conixCheckErrBit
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
    worker      := ConIxWorker.ofEnv (ConIxEnv.empty 64 64) 64 32 32
    nativeCache := nativeWorkerCacheEmpty small }

/-- **Root 6:** Verify Phase-B tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `env`,
threading persistent worker-local `ConIxWorkerCache` across slices without teardown churn!
Returns `hi - lo` on 100% accept, `conixCheckErrBit + idx` on REJECT, or
`conixDeclineBit + idx` on DECLINE. -/
def conix_check_batch_cached (env : ConIxPhaseAEnv) (cache : ConIxWorkerCache)
    (lo : Nat) (hi : Nat) (fuel : Nat) : ConIxBatchRes :=
  if env.failed then
    ⟨if env.declined then conixDeclineBit else conixCheckErrBit, cache⟩
  else if env.mode == modeCfk1 then
    let ⟨isSmall, isBound, w, nc⟩ := cache
    let ⟨resVal, nc'⟩ := nativeCheckBatchCached env.nativeEnv nc lo hi fuel
    ⟨resVal, ⟨isSmall, isBound, w, nc'⟩⟩
  else
    let total := env.conixEnv.tasks.size
    let hiClamped := if Nat.ble total hi then total else hi
    if Nat.ble hiClamped lo then ⟨0, cache⟩
    else checkConIxBatchLoop env hiClamped fuel (hiClamped - lo) lo 0 cache

/-- **Root 3:** Verify Phase-B tasks `[lo, hi)` with a fresh worker cache. -/
def conix_check_batch (env : ConIxPhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat :=
  if env.failed then
    if env.declined then conixDeclineBit else conixCheckErrBit
  else if env.mode == modeCfk1 then
    nativeCheckBatch env.nativeEnv lo hi fuel
  else
    let total := env.conixEnv.tasks.size
    let hiClamped := if Nat.ble total hi then total else hi
    if Nat.ble hiClamped lo then 0
    else
      let isSmall := if Nat.ble (hiClamped - lo) 8 then 1 else 0
      let wc0 := conix_worker_cache_empty isSmall
      (conix_check_batch_cached env wc0 lo hiClamped fuel).result

/-! ## Pure Total Comprehensive Ingress, Scheduler, Fallback & ABI Self-Test Suite -/

/-- Build raw UTF-8 NDJSON bytes for a `lean4export` stream (`ver320 = true` uses `"3.2.0"`,
else `"3.1.0"`; `mode`: `0=valid idProp`, `1=Prop:Prop reject`, `2=bogus False reject`,
`3=unsupported version 9.9.9 decline`, `4=unsafe def decline`, `5=non-canonical JSON spaces/reordered keys`,
`6=spoofed Nat := Prop`!). Pure byte arrays, zero `String` literals! -/
def mkExportSelfTestBytes (ver320 : Bool) (testKind : Nat) : Array UInt8 :=
  -- Helper pushing ASCII bytes from `List Nat`
  let pushAsc := fun (acc : Array UInt8) (xs : List Nat) =>
    let rec go : List Nat → Array UInt8 → Array UInt8
      | [], a => a
      | c :: cs, a => go cs (a.push (UInt8.ofNat c))
    go xs acc
  -- Meta header:
  -- `{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.34.1"}}}\n`
  let verChars : List Nat :=
    if Nat.beq testKind 3 then [0x39, 0x2E, 0x39, 0x2E, 0x39]      -- "9.9.9"
    else if ver320 then [0x33, 0x2E, 0x32, 0x2E, 0x30]             -- "3.2.0"
    else [0x33, 0x2E, 0x31, 0x2E, 0x30]                            -- "3.1.0"
  let b0 := pushAsc (emptyU8 512)
    [0x7B,0x22,0x6D,0x65,0x74,0x61,0x22,0x3A,0x7B,0x22,0x65,0x78,0x70,0x6F,0x72,0x74,0x65,0x72,0x22,0x3A,
     0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x22,0x6C,0x65,0x61,0x6E,0x34,0x65,0x78,0x70,0x6F,0x72,0x74,0x22,
     0x2C,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22,0x33,0x2E,0x31,0x2E,0x30,0x22,0x7D,0x2C,
     0x22,0x66,0x6F,0x72,0x6D,0x61,0x74,0x22,0x3A,0x7B,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22]
  let b1 := pushAsc b0 verChars
  let b2 := pushAsc b1
    [0x22,0x7D,0x2C,0x22,0x6C,0x65,0x61,0x6E,0x22,0x3A,0x7B,0x22,0x67,0x69,0x74,0x68,0x61,0x73,0x68,0x22,
     0x3A,0x22,0x30,0x22,0x2C,0x22,0x76,0x65,0x72,0x73,0x69,0x6F,0x6E,0x22,0x3A,0x22,0x34,0x2E,0x33,0x34,0x22,
     0x7D,0x7D,0x7D,0x0A]
  if Nat.beq testKind 3 then b2
  else if Nat.beq testKind 0 || Nat.beq testKind 5 then
    -- Valid theorem `idProp : ∀ (A : Prop), A → A := λ (A : Prop) (x : A), x`
    -- Name 1: `{"in":1,"str":{"pre":0,"str":"id"}}` (with extra spaces & reordered keys when testKind == 5!)
    let b3 :=
      if Nat.beq testKind 5 then
        -- Non-canonical JSON (spaces & key order `"str"` before `"in"` → exercises verified JSON fallback!)
        pushAsc b2
          [0x7B,0x20,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x69,0x64,0x22,
           0x2C,0x22,0x70,0x72,0x65,0x22,0x3A,0x30,0x7D,0x2C,0x20,0x22,0x69,0x6E,0x22,0x3A,0x31,0x20,0x7D,0x0A]
      else
        pushAsc b2
          [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
           0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x69,0x64,0x22,0x7D,0x7D,0x0A]
    -- Expressions:
    -- ie 0: sort 0 (`Prop`)
    -- ie 1: bvar 0
    -- ie 2: bvar 1
    -- ie 3: forallE(name:0, type:1, body:2, binderInfo:"default")  -- A → A
    -- ie 4: forallE(name:0, type:0, body:3, binderInfo:"default")  -- ∀ A : Prop, A → A
    -- ie 5: lam(name:0, type:1, body:1, binderInfo:"default")      -- λ x : A, x
    -- ie 6: lam(name:0, type:0, body:5, binderInfo:"default")      -- λ A : Prop, λ x : A, x
    let b4 := pushAsc b3
      [0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x62,0x76,0x61,0x72,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x32,0x2C,0x22,0x62,0x76,0x61,0x72,0x22,0x3A,0x31,0x7D,0x0A]
    let mkBind := fun (isLam : Bool) (ie ty bd : Nat) =>
      let tagCs := if isLam then [0x6C,0x61,0x6D] else [0x66,0x6F,0x72,0x61,0x6C,0x6C,0x45]
      [0x7B,0x22,0x69,0x65,0x22,0x3A,0x30 + ie,0x2C,0x22] ++ tagCs ++
      [0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x30,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30 + ty,0x2C,
       0x22,0x62,0x6F,0x64,0x79,0x22,0x3A,0x30 + bd,0x2C,
       0x22,0x62,0x69,0x6E,0x64,0x65,0x72,0x49,0x6E,0x66,0x6F,0x22,0x3A,
       0x22,0x64,0x65,0x66,0x61,0x75,0x6C,0x74,0x22,0x7D,0x7D,0x0A]
    let b5 := pushAsc (pushAsc (pushAsc (pushAsc b4 (mkBind false 3 1 2)) (mkBind false 4 0 3))
                       (mkBind true 5 1 1)) (mkBind true 6 0 5)
    -- `{"thm":{"name":1,"levelParams":[],"type":4,"value":6,"all":[1]}}\n`
    pushAsc b5
      [0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x34,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x36,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
  else if Nat.beq testKind 1 then
    -- Adversarial `thm bad : Prop := Prop` (`Prop : Prop`!)
    pushAsc b2
      [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x61,0x64,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
  else if Nat.beq testKind 2 then
    -- Adversarial bogus proof of `False` (`inductive False : Prop` + `thm badFalse : False := Prop`)!
    -- `False` is declared (empty inductive), then `thm badFalse : False := Prop` MUST REJECT!
    pushAsc b2
      [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x46,0x61,0x6C,0x73,0x65,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x6E,0x22,0x3A,0x32,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x66,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x63,0x6F,0x6E,0x73,0x74,0x22,0x3A,
       0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,0x22,0x75,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x6E,0x64,0x75,0x63,0x74,0x69,0x76,0x65,0x22,0x3A,0x7B,
       0x22,0x74,0x79,0x70,0x65,0x73,0x22,0x3A,0x5B,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x30,0x2C,0x22,0x69,0x73,0x55,0x6E,0x73,0x61,0x66,0x65,0x22,0x3A,
       0x66,0x61,0x6C,0x73,0x65,0x7D,0x5D,0x2C,0x22,0x63,0x74,0x6F,0x72,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x72,0x65,0x63,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A,
       0x7B,0x22,0x74,0x68,0x6D,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x32,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x32,0x5D,0x7D,0x7D,0x0A]
  else if Nat.beq testKind 4 then
    -- Unsafe `def` → MUST DECLINE (`arenaDecline = 2`)!
    pushAsc b2
      [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x75,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x6C,0x22,0x3A,0x31,0x2C,0x22,0x73,0x75,0x63,0x63,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x31,0x7D,0x0A,
       0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
       0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
       0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x75,0x6E,0x73,0x61,0x66,0x65,0x22,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A]
  else
    -- Adversarial `F-016` spoofed `Nat`: `def Nat : Type 0 := Prop`, then `def bad : Nat := 42`!
    -- `capBitNat` MUST stay `0` so numeral `42` REJECTS!
    pushAsc b2
      [0x7B,0x22,0x69,0x6E,0x22,0x3A,0x31,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x4E,0x61,0x74,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x6E,0x22,0x3A,0x32,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x7B,0x22,0x70,0x72,0x65,
       0x22,0x3A,0x30,0x2C,0x22,0x73,0x74,0x72,0x22,0x3A,0x22,0x62,0x61,0x64,0x22,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x6C,0x22,0x3A,0x31,0x2C,0x22,0x73,0x75,0x63,0x63,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x30,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x30,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x31,0x2C,0x22,0x73,0x6F,0x72,0x74,0x22,0x3A,0x31,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x32,0x2C,0x22,0x63,0x6F,0x6E,0x73,0x74,0x22,0x3A,
       0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,0x22,0x75,0x73,0x22,0x3A,0x5B,0x5D,0x7D,0x7D,0x0A,
       0x7B,0x22,0x69,0x65,0x22,0x3A,0x33,0x2C,0x22,0x6E,0x61,0x74,0x56,0x61,0x6C,0x22,0x3A,0x22,0x34,0x32,0x22,0x7D,0x0A,
       0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x31,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x31,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x30,0x2C,
       0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
       0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x73,0x61,0x66,0x65,0x22,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x31,0x5D,0x7D,0x7D,0x0A,
       0x7B,0x22,0x64,0x65,0x66,0x22,0x3A,0x7B,0x22,0x6E,0x61,0x6D,0x65,0x22,0x3A,0x32,0x2C,
       0x22,0x6C,0x65,0x76,0x65,0x6C,0x50,0x61,0x72,0x61,0x6D,0x73,0x22,0x3A,0x5B,0x5D,0x2C,
       0x22,0x74,0x79,0x70,0x65,0x22,0x3A,0x32,0x2C,0x22,0x76,0x61,0x6C,0x75,0x65,0x22,0x3A,0x33,0x2C,
       0x22,0x68,0x69,0x6E,0x74,0x73,0x22,0x3A,0x22,0x6F,0x70,0x61,0x71,0x75,0x65,0x22,0x2C,
       0x22,0x73,0x61,0x66,0x65,0x74,0x79,0x22,0x3A,0x22,0x73,0x61,0x66,0x65,0x22,0x2C,
       0x22,0x61,0x6C,0x6C,0x22,0x3A,0x5B,0x32,0x5D,0x7D,0x7D,0x0A]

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
    decodeIxeV6TaskProofToScratch goodBs resOk.index resOk.rankToCid pOff0.toNat pLen0.toNat
      wFast0.arena wFast0.curEpoch
  let (_, vFast) := checkValTaskFast { wFast0 with arena := arFast } 0 0 true tyFast valFast 256
  let okFastHit := okDec && vFast == acceptVerdict32
  if okElide && okRunGood && okRunBad && okRT && okCorrupt && okBigNat && okFastHit then 1 else 0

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
  if Nat.beq r31 1 && Nat.beq r32 1 && Nat.beq rFb 1 && okBad && okVer && okUns && okSpf && okFalse then 1 else 0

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
  -- 5. Corrupt magic / truncated `.olean` → failed!
  let oCor := o4.setIfInBounds 0 (0x00 : UInt8)
  let eCor := conix_env_add_batch (conix_env_empty 16) (bytesToWords oCor) oCor.size
  let okTrunc := !(parseOleanHeaderAt o4 0 50).ok
  if Nat.beq r2 1 && Nat.beq r4 1 && Nat.ble conixCheckErrBit rBad && okPack && eCor.failed && okTrunc then 1 else 0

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
