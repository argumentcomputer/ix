module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ProofBlank
public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Machine
public import IxCK.Kernel.Checker.Utf8Nat

@[expose] public section

/-!
# Accept-Only Fast-Path Type Inference & Conversion Engine (`IxCK.ConIx.Fast`)

Implements the complete `ConIx-KHM` fast-path engine (`con-ix-06-design.md` §1–§2):
* **Lazy `(ExprId, EnvOff)` application-spine typing (`inferSpineKhm`):**
  Checks `f a_0 ... a_{k-1}` by walking `f`'s `∀`-telescope lazily against
  `WmArea.envExprs` — allocating **zero** intermediate substituted `Π`-types.
* **Certified Krivine Head Machine integration (`whnfKhm` / `whnfCoreKhm`):**
  Runs `Machine.wmRunStep` on `WmArea`, resuming `.needBeta`, `.needProjCert`,
  and `.needIotaCert` directly inside the mutual SCC so both `pw.isNever` fast
  paths AND certified polymorphic β/proj/ι steps refine `IxCK.Rules.{Red,Infer,DefEq}`.
* **Masked same-head conversion & proof-blanking (`defEqConstSpineMasked`):**
  Uses per-constant `(npMaskLo, npMaskHi)` and `blankHandle = 1` to skip evaluating
  and comparing `0`-bit `Prop` proof arguments via `DefEq.proofFast` / `DefEq.proofIrrel`.
* **Positive-only epoch-stamped caches (`reqLim ≤ taskLimit` + `capsCompatible`):**
  Every cached entry records exact transitive `maxReadLim`, preserving soundness across
  out-of-order namespace-scheduled chunks (`IxCK.Kernel.Rules.Transport.weaken`) with
  `O(1)` `resetSession` (zero `free`, zero `memset`).
* **Accept-only refinement (`1` = `ACCEPT`, `0` = `FALLBACK`):**
  Any rejected term, fuel/capacity boundary, or rare edge case returns `0` (`FALLBACK`)
  so Track 2 delegates to verified `IxCK.Kernel.Checker.Native`.
-/

set_option autoImplicit false

namespace Ix.ConIx

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Per-Worker Phase-B State (`ConIxWorker`, zero shared writes) -/

/-- Complete per-worker `PhaseB` execution state (`~20 MiB` full profile,
`~11 MiB` 32T L3-compact profile, smaller for tests). Zero shared writes to `PhaseA`. -/
structure ConIxWorker where
  arena      : ConIxArena
  wm         : WmArea
  fvars      : ScopedFVarTable
  whnfCoreC  : EpochMap32
  whnfC      : EpochMap32
  rawWhnfC   : EpochMap32
  deltaC     : EpochMap32
  instC      : EpochMap64
  inferC     : EpochMap32
  inferIOC   : EpochMap32
  defeqC     : EpochMap64
  defeqFailC : EpochMap64
  lvlLeqC    : EpochMap64
  curEpoch   : UInt32
  taskEpoch  : UInt32
  taskLimit  : UInt32
  taskCaps   : UInt32
  maxReadLim : UInt32
  deriving Inhabited

namespace ConIxWorker

/-- Allocate a worker over immutable `PhaseA` `env` (`scratchExprCap` controls per-worker RSS). -/
def ofEnv (env : ConIxEnv) (scratchExprCap : Nat := 16384)
    (cacheCap : Nat := 4096) (maxFVars : Nat := 4096) : ConIxWorker :=
  let lvlCap := natMax 256 (scratchExprCap / 4)
  let wmCap := natMax 2048 (natMin 4096 (scratchExprCap / 32))
  { arena      := ConIxArena.ofEnv env scratchExprCap lvlCap
    wm         := WmArea.empty wmCap wmCap 1024 512
    fvars      := ScopedFVarTable.empty maxFVars 1024
    whnfCoreC  := EpochMap32.empty cacheCap 8
    whnfC      := EpochMap32.empty cacheCap 7
    rawWhnfC   := EpochMap32.empty (natMax 256 (cacheCap / 2)) 7
    deltaC     := EpochMap32.empty (natMax 256 (cacheCap / 2)) 8
    instC      := EpochMap64.empty (natMax 256 (cacheCap / 2)) 6
    inferC     := EpochMap32.empty cacheCap 6
    inferIOC   := EpochMap32.empty (natMax 256 (cacheCap / 2)) 6
    defeqC     := EpochMap64.empty (cacheCap * 2) 8
    defeqFailC := EpochMap64.empty (cacheCap * 2) 6
    lvlLeqC    := EpochMap64.empty (natMax 256 (cacheCap / 2)) 8
    curEpoch   := initEpoch32
    taskEpoch  := initEpoch32
    taskLimit  := (0 : UInt32)
    taskCaps   := (0 : UInt32)
    maxReadLim := (0 : UInt32) }

@[inline] def noteReadLim (w : ConIxWorker) (lim : UInt32) : ConIxWorker :=
  if u32Le lim w.maxReadLim then w
  else { w with maxReadLim := lim }

/-- `O(1)` session reset (5 scalar cursor/epoch stores, zero `free`, zero `memset`).
Only performs one linear `clearStamps` pass on `0xFFFFFFFF` epoch wraparound. -/
def resetSession (w : ConIxWorker) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  let (ep', wrapped) := nextEpoch ep
  if wrapped then
    ⟨ar.resetBump.clearStamps, wm.reset, fv.resetSession.clearStamps,
     wcc.clearStamps, wc.clearStamps, rwc.clearStamps, dc.clearStamps,
     ic.clearStamps, inf.clearStamps, iio.clearStamps, deq.clearStamps, dfc, ll.clearStamps,
     ep', te, tl, tc, (0 : UInt32)⟩
  else
    ⟨ar.resetBump, wm.reset, fv.resetSession,
     wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll,
     ep', te, tl, tc, (0 : UInt32)⟩

/-- Prepare worker for checking a task at `(declLimit, capsSnap)`.
Keeps all positive epoch caches warm across tasks unless scratch/fvar usage crossed 75%;
bumps `taskEpoch` in `O(1)` so per-task negative `defeqFailC` starts fresh on every task! -/
def beginTask (w : ConIxWorker) (declLimit capsSnap : UInt32) : ConIxWorker :=
  let w1 :=
    if w.arena.needsReset || w.fvars.needsReset then w.resetSession
    else
      let ar := w.arena; let wm := w.wm; let fv := w.fvars
      let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
      let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
      let dfc := w.defeqFailC; let ll := w.lvlLeqC
      let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
      ⟨ar, wm.reset, fv.resetActiveDepth, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩
  let ar1 := w1.arena; let wm1 := w1.wm; let fv1 := w1.fvars
  let wcc1 := w1.whnfCoreC; let wc1 := w1.whnfC; let rwc1 := w1.rawWhnfC; let dc1 := w1.deltaC
  let ic1 := w1.instC; let inf1 := w1.inferC; let iio1 := w1.inferIOC; let deq1 := w1.defeqC
  let dfc1 := w1.defeqFailC; let ll1 := w1.lvlLeqC
  let ep1 := w1.curEpoch; let te1 := w1.taskEpoch
  let (te', twr) := nextEpoch te1
  let dfc := if twr then dfc1.clearStamps else dfc1
  ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc, ll1,
   ep1, te', declLimit, capsSnap, (0 : UInt32)⟩

/-- Extract `WmState` view for calling `Machine.lean` transitions. -/
@[inline] def toWmState (w : ConIxWorker) : WmState :=
  { arena      := w.arena
    wm         := w.wm
    rawWhnfC   := w.rawWhnfC
    deltaC     := w.deltaC
    instC      := w.instC
    lvlLeqC    := w.lvlLeqC
    curEpoch   := w.curEpoch
    taskLimit  := w.taskLimit
    taskCaps   := w.taskCaps
    maxReadLim := w.maxReadLim }

/-- Merge updated `WmState` back into `ConIxWorker`. -/
@[inline] def ofWmState (w : ConIxWorker) (st : WmState) : ConIxWorker :=
  { w with
    arena      := st.arena
    wm         := st.wm
    rawWhnfC   := st.rawWhnfC
    deltaC     := st.deltaC
    instC      := st.instC
    lvlLeqC    := st.lvlLeqC
    maxReadLim := st.maxReadLim }

/-- Monomorphic linear-return wrappers for `WmState` transitions (`rc = 1` without `toWmState`/`ofWmState` COW). -/
structure RunWmExpr where
  worker : ConIxWorker
  expr   : ExprId

structure RunWmStep where
  worker : ConIxWorker
  step   : WmStepRes

structure RunWmBool where
  worker : ConIxWorker
  flag   : Bool

/-- Linear (`rc = 1`) `wmDelta` wrapper: projects all `ConIxWorker` fields before
entering `wmDelta` so `w` is dead (`arena`/`wm`/`rawWhnfC`/`deltaC`/`instC`/`lvlLeqC` stay strictly exclusive!). -/
@[inline] def runWmDelta (w : ConIxWorker) (wm1 : WmArea) (head : ExprId) (fuel : Nat) :
    RunWmExpr :=
  let ar0 := w.arena; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := wmDelta ⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ head fuel
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 1`) `wmInstLevelsCached` wrapper: session-cached `exprInstLevels`. -/
@[inline] def runWmInstLevelsCached (w : ConIxWorker) (constExpr rawExpr : ExprId) (nLvls fuel : Nat) :
    RunWmExpr :=
  let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := wmInstLevelsCached ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ constExpr rawExpr nLvls fuel
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 0`) `wmRunLoop` wrapper with `0`-step `UnboxProd`/`SmallInline` barrier
so `whnfResumeLoop` never sees a local `ConIxWorker.mk` constructor on self-calls. -/
def runWmRunLoopGo (w : ConIxWorker) (fuel : Nat) (doDelta allowZeta : Bool)
    (cur argBase projBase : UInt32) : Nat → RunWmStep
  | 0 =>
    let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
    let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
    let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
    let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
    let p := wmRunLoop fuel doDelta allowZeta ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ cur argBase projBase
    let st1 := p.1
    ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩
  | n + 1 => runWmRunLoopGo w fuel doDelta allowZeta cur argBase projBase n

@[inline] def runWmRunLoop (w : ConIxWorker) (fuel : Nat) (doDelta allowZeta : Bool)
    (cur argBase projBase : UInt32) : RunWmStep :=
  runWmRunLoopGo w fuel doDelta allowZeta cur argBase projBase 0

/-- Linear (`rc = 1`) `wmIotaAfterMajor` wrapper for certified `.needIotaMajorWhnf` resumption. -/
@[inline] def runWmIotaAfterMajor (w : ConIxWorker) (recHead majW recCid majorIdx rulePrefix
    needArgs numLvls recTop outerArgBase outerProjBase : UInt32) : RunWmStep :=
  let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := wmIotaAfterMajor 1024 512 ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
    ar0.env.consts recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 1`) `wmFinishStuck` wrapper for stuck recursor unwinding after `.needIotaMajorWhnf`. -/
def runWmFinishStuck (w : ConIxWorker) (fuel : Nat) (allowZeta : Bool)
    (cur argBase projBase : UInt32) : RunWmStep :=
  let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := wmFinishStuck fuel allowZeta ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ cur argBase projBase
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 1`) `constLvlsIsEquiv` wrapper. -/
@[inline] def runConstLvlsIsEquiv (w : ConIxWorker) (wm2 : WmArea) (h1 h2 : ExprId) :
    RunWmBool :=
  let ar0 := w.arena; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := constLvlsIsEquiv ⟨ar0, wm2, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ h1 h2
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 1`) `wmInstEnv` wrapper: consumes `w` before entering `wmInstEnv` so
`w.arena` stays strictly exclusive (`rc = 1`, zero `ScratchExprSoA` COW copies!). -/
@[inline] def runWmInstEnv (w : ConIxWorker) (envBase envLen : UInt32) (fuel : Nat) (e : ExprId) :
    RunWmExpr :=
  if envLen == (0 : UInt32) then ⟨w, e⟩
  else
    let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
    let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
    let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
    let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
    let p := wmInstEnv wm0 envBase envLen ep0 fuel ar0 (0 : UInt32) e
    ⟨⟨p.1, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, p.2⟩

/-- Linear (`rc = 1`) `lvlIsEquiv` wrapper. -/
@[inline] def runLvlIsEquiv (w : ConIxWorker) (u1 u2 : LevelId) (fuel : Nat) :
    RunWmBool :=
  let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := lvlIsEquiv ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ u1 u2 fuel
  let st1 := p.1
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, p.2⟩

/-- Linear (`rc = 0`) `constLvlsIsEquiv` wrapper consuming `w` (no duplicate `w.wm` argument). -/
@[inline] abbrev runConstLvlsIsEquivSelf (w : ConIxWorker) (h1 h2 : ExprId) :
    RunWmBool :=
  let ar0 := w.arena; let wm0 := w.wm; let fv0 := w.fvars
  let wcc0 := w.whnfCoreC; let wc0 := w.whnfC; let rwc0 := w.rawWhnfC; let dc0 := w.deltaC; let ic0 := w.instC; let inf0 := w.inferC
  let iio0 := w.inferIOC; let deq0 := w.defeqC; let dfc0 := w.defeqFailC; let ll0 := w.lvlLeqC
  let ep0 := w.curEpoch; let te0 := w.taskEpoch; let tl0 := w.taskLimit; let tc0 := w.taskCaps; let mrl0 := w.maxReadLim
  let p := constLvlsIsEquiv ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ h1 h2
  let st1 := p.1; let ok := p.2
  ⟨⟨st1.arena, st1.wm, fv0, wcc0, wc0, st1.rawWhnfC, st1.deltaC, st1.instC, inf0, iio0, deq0, dfc0, st1.lvlLeqC, ep0, te0, tl0, tc0, st1.maxReadLim⟩, ok⟩

/-- Linear (`rc = 0`) cache insert helpers (`rfl`-equivalent to struct updates, zero COW copies!). -/
@[inline] abbrev insertWhnfC (w : ConIxWorker) (e out subReq savedLim : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  ⟨ar, wm, fv, wcc, wc.insert e out subReq tc ep, rwc, dc, ic, inf, iio, deq, dfc, ll,
   ep, te, tl, tc, u32Max savedLim subReq⟩

@[inline] abbrev insertWhnfCoreC (w : ConIxWorker) (e out subReq savedLim : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  ⟨ar, wm, fv, wcc.insert e out subReq tc ep, wc, rwc, dc, ic, inf, iio, deq, dfc, ll,
   ep, te, tl, tc, u32Max savedLim subReq⟩

@[inline] abbrev insertInferIOC (w : ConIxWorker) (e tyOut subReq savedLim : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  ⟨ar, wm, fv, wcc, wc, rwc, dc, ic, inf, iio.insert e tyOut subReq tc ep, deq, dfc, ll,
   ep, te, tl, tc, u32Max savedLim subReq⟩

@[inline] abbrev insertInferC (w : ConIxWorker) (e tyOut subReq savedLim : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  ⟨ar, wm, fv, wcc, wc, rwc, dc, ic, inf.insert e tyOut subReq tc ep, iio, deq, dfc, ll,
   ep, te, tl, tc, u32Max savedLim subReq⟩

@[inline] abbrev insertDefEqC (w : ConIxWorker) (key : UInt64) (val subReq savedLim : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps
  ⟨ar, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq.insert key val subReq tc ep, dfc, ll,
   ep, te, tl, tc, u32Max savedLim subReq⟩

@[inline] abbrev insertDefEqFailC (w : ConIxWorker) (key : UInt64) (savedLim : UInt32) (doInsert : Bool) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let dfc1 := if doInsert then dfc.insertSession key (1 : UInt32) te else dfc
  ⟨ar, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc1, ll,
   ep, te, tl, tc, u32Max savedLim mrl⟩

/-- Linear (`rc = 0`) `arena`/`wm`/`fvars` mutators (`0`-step `UnboxProd`/`SmallInline`
barriers on self-call hot paths so `whnfResumeLoop`, `checkTelescopeCertsKhm`, and
`inferSpineWalkKhm` never trigger `UnboxProd` `needsMaterialize` `inc` storms!). -/
def withWmInst1Go (w : ConIxWorker) (fuel : Nat) (body arg : ExprId) : Nat → ConIxWorker × ExprId
  | 0 =>
    let ar := w.arena; let wm := w.wm; let fv := w.fvars
    let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
    let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
    let dfc := w.defeqFailC; let ll := w.lvlLeqC
    let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
    let p := wmInst1 fuel ar wm body arg ep
    let a1 := p.1; let p2 := p.2; let wm1 := p2.1; let red := p2.2
    (⟨a1, wm1, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, red)
  | n + 1 => withWmInst1Go w fuel body arg n

@[inline] abbrev withWmInst1 (w : ConIxWorker) (fuel : Nat) (body arg : ExprId) : ConIxWorker × ExprId :=
  withWmInst1Go w fuel body arg 0

@[inline] abbrev withUnwindApp (w : ConIxWorker) (fuel : Nat) (e : ExprId) : ConIxWorker × ExprId × Bool :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let p := unwindAppToStackLoop ar fuel wm e
  let wm1 := p.1; let p2 := p.2; let hd := p2.1; let ok := p2.2
  (⟨ar, wm1, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, hd, ok)

def withPushEnvGo (w : ConIxWorker) (arg : ExprId) : Nat → ConIxWorker × Bool
  | 0 =>
    let ar := w.arena; let wm := w.wm; let fv := w.fvars
    let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
    let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
    let dfc := w.defeqFailC; let ll := w.lvlLeqC
    let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
    let p := wm.pushEnv arg
    let wm1 := p.1; let ok := p.2
    (⟨ar, wm1, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, ok)
  | n + 1 => withPushEnvGo w arg n

@[inline] abbrev withPushEnv (w : ConIxWorker) (arg : ExprId) : ConIxWorker × Bool :=
  withPushEnvGo w arg 0

@[inline] abbrev withMkConst0 (w : ConIxWorker) (cid : ConstId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let p := ar.mkConst0 cid ep
  let ar1 := p.1; let id := p.2
  (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, id)

@[inline] abbrev withMkNatLit (w : ConIxWorker) (n : Nat) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let p := ar.mkNatLit n ep
  let ar1 := p.1; let id := p.2
  (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, id)

@[inline] abbrev withMkApp (w : ConIxWorker) (fn arg : ExprId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let p := ar.mkApp fn arg ep
  let ar1 := p.1; let id := p.2
  (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, id)

@[inline] abbrev withMkProj (w : ConIxWorker) (sc fi sub : UInt32) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let p := ar.mkProj sc fi sub ep
  let ar1 := p.1; let id := p.2
  (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, id)

@[inline] abbrev withMkLvlSuccSort (w : ConIxWorker) (u : LevelId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (ar1, su) := ar.mkLvlSucc u ep
  if isSentinel32 su then
    (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32)
  else
    let (ar2, res) := ar1.mkSort su ep
    (⟨ar2, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, res)

@[inline] abbrev withMkLvlIMaxSort (w : ConIxWorker) (u v : LevelId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (ar1, im) := ar.mkLvlIMax u v ep
  if isSentinel32 im then
    (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32)
  else
    let (ar2, res) := ar1.mkSort im ep
    (⟨ar2, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, res)

@[inline] abbrev withAbstractForallE (w : ConIxWorker) (fvId : UInt32) (wmFuel : Nat)
    (dom body pw : ExprId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (ar1, bAbs) := wmAbstract1 fvId ep wmFuel ar (0 : UInt32) body
  if isSentinel32 bAbs then
    (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32)
  else
    let (ar2, res) := ar1.mkForallE dom bAbs pw ep
    (⟨ar2, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, res)

@[inline] abbrev withAbstractLam (w : ConIxWorker) (fvId : UInt32) (wmFuel : Nat)
    (dom body pw : ExprId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (ar1, bAbs) := wmAbstract1 fvId ep wmFuel ar (0 : UInt32) body
  if isSentinel32 bAbs then
    (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32)
  else
    let (ar2, res) := ar1.mkLam dom bAbs pw ep
    (⟨ar2, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, res)

@[inline] abbrev withAbstractLetE (w : ConIxWorker) (fvId : UInt32) (wmFuel : Nat)
    (ty val body : ExprId) : ConIxWorker × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (ar1, bAbs) := wmAbstract1 fvId ep wmFuel ar (0 : UInt32) body
  if isSentinel32 bAbs then
    (⟨ar1, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32)
  else
    let (ar2, res) := ar1.mkLetE ty val bAbs ep
    (⟨ar2, wm, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, res)

@[inline] abbrev withOpenBinderInst1 (w : ConIxWorker) (wmFuel : Nat) (dom body : ExprId)
    (domIsProp : Bool) : ConIxWorker × UInt32 × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (fv1, openRes) := fv.openBinder ar dom ep domIsProp
  let arO := openRes.arena; let fvId := openRes.fvarId; let fvExpr := openRes.fvarExpr
  if isSentinel32 fvExpr then
    (⟨arO, wm, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, (0 : UInt32), fallbackSentinel32)
  else
    let (ar2, wm2, bodyOpen) := wmInst1 wmFuel arO wm body fvExpr ep
    if isSentinel32 bodyOpen then
      (⟨ar2, wm2, fv1.closeBinder, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, (0 : UInt32), fallbackSentinel32)
    else
      (⟨ar2, wm2, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fvId, bodyOpen)

@[inline] abbrev withOpenBinderInst2 (w : ConIxWorker) (wmFuel : Nat) (dom bodyA bodyB : ExprId) :
    ConIxWorker × ExprId × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (fv1, openRes) := fv.openBinder ar dom ep false
  let arO := openRes.arena; let fvExpr := openRes.fvarExpr
  if isSentinel32 fvExpr then
    (⟨arO, wm, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32, fallbackSentinel32)
  else
    let (ar1, wm1, b1) := wmInst1 wmFuel arO wm bodyA fvExpr ep
    let (ar2, wm2, b2) :=
      if isSentinel32 b1 then (ar1, wm1, fallbackSentinel32)
      else wmInst1 wmFuel ar1 wm1 bodyB fvExpr ep
    if isSentinel32 b2 then
      (⟨ar2, wm2, fv1.closeBinder, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, b1, fallbackSentinel32)
    else
      (⟨ar2, wm2, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, b1, b2)

@[inline] abbrev withOpenBinderEta (w : ConIxWorker) (wmFuel : Nat) (dom body1 other : ExprId) :
    ConIxWorker × ExprId × ExprId :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (fv1, openRes) := fv.openBinder ar dom ep false
  let arO := openRes.arena; let fvExpr := openRes.fvarExpr
  if isSentinel32 fvExpr then
    (⟨arO, wm, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, fallbackSentinel32, fallbackSentinel32)
  else
    let (ar1, wm1, b1Open) := wmInst1 wmFuel arO wm body1 fvExpr ep
    let (ar2, appOther) :=
      if isSentinel32 b1Open then (ar1, fallbackSentinel32)
      else ar1.mkApp other fvExpr ep
    if isSentinel32 appOther then
      (⟨ar2, wm1, fv1.closeBinder, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, b1Open, fallbackSentinel32)
    else
      (⟨ar2, wm1, fv1, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, b1Open, appOther)

/-- Structural well-formedness invariant of `ConIxWorker` for Track 3 (`FastSound.lean`). -/
def WellFormed (w : ConIxWorker) : Prop :=
  w.curEpoch ≠ (0 : UInt32) ∧
  w.arena.wellFormed w.curEpoch ∧
  w.wm.WellFormed ∧
  w.fvars.ScopeValid w.curEpoch ∧
  w.whnfCoreC.WellFormed ∧ w.whnfCoreC.StampsBounded w.curEpoch ∧
  w.whnfC.WellFormed ∧ w.whnfC.StampsBounded w.curEpoch ∧
  w.rawWhnfC.WellFormed ∧ w.rawWhnfC.StampsBounded w.curEpoch ∧
  w.deltaC.WellFormed ∧ w.deltaC.StampsBounded w.curEpoch ∧
  w.instC.WellFormed ∧ w.instC.StampsBounded w.curEpoch ∧
  w.inferC.WellFormed ∧ w.inferC.StampsBounded w.curEpoch ∧
  w.inferIOC.WellFormed ∧ w.inferIOC.StampsBounded w.curEpoch ∧
  w.defeqC.WellFormed ∧ w.defeqC.StampsBounded w.curEpoch ∧
  w.lvlLeqC.WellFormed ∧ w.lvlLeqC.StampsBounded w.curEpoch

end ConIxWorker

/-- Restore `(argSp, projSp)` on `w.wm` linearly (`rc = 1`) without duplicating 18-field struct updates. -/
def restoreWmStacks (w : ConIxWorker) (ab pb : UInt32) : ConIxWorker :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  ⟨ar, (wm.setArgSp ab).setProjSp pb, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩

/-- Replace `w.wm` with `wm.setArgSp ab` linearly (`0`-step `UnboxProd`/`SmallInline` barrier). -/
def setWorkerArgSpGo (w : ConIxWorker) (wm : WmArea) (ab : UInt32) : Nat → ConIxWorker
  | 0 =>
    let ar := w.arena; let fv := w.fvars
    let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
    let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
    let dfc := w.defeqFailC; let ll := w.lvlLeqC
    let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
    ⟨ar, wm.setArgSp ab, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩
  | n + 1 => setWorkerArgSpGo w wm ab n

def setWorkerArgSp (w : ConIxWorker) (wm : WmArea) (ab : UInt32) : ConIxWorker :=
  setWorkerArgSpGo w wm ab 0

/-- Flat 3-field result of `resolveIotaAfterMajor` (avoids nested `Prod` matchers in `whnfResumeLoop`). -/
structure ResolveIotaRes where
  w        : ConIxWorker
  step     : WmStepRes
  resumeAB : Option UInt32

/-- Non-recursive continuation after certified major-premise WHNF in `whnfResumeLoop`.
Returns `⟨wOut, stepOut, resumeAB?⟩`: when `resumeAB? = some oAB`, `stepOut = .done rIota`
and `whnfResumeLoop` continues on `rIota` at `(oAB, projBase)`; otherwise `stepOut` feeds
directly into the shared `whnfResumeLoop` dispatch (`.done out`, `.needIotaCert ...`, or `.fallback`). -/
def resolveIotaAfterMajor (w2 : ConIxWorker) (fuel' : Nat)
    (recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerAB outerPB : UInt32) :
    ResolveIotaRes :=
  let ⟨w3, iotaRes⟩ := w2.runWmIotaAfterMajor recHead majW recCid majorIdx rulePrefix
    needArgs numLvls recTop outerAB outerPB
  match iotaRes with
  | .done rIota =>
    if rIota != nullHandle then ⟨w3, .done rIota, some outerAB⟩
    else
      let ⟨w4, finRes⟩ := w3.runWmFinishStuck fuel' true recHead outerAB outerPB
      match finRes with
      | .done out => ⟨w4, .done out, none⟩
      | _ => ⟨restoreWmStacks w4 outerAB outerPB, .fallback, none⟩
  | .needIotaCert recTy ctorTy recArgBase majorIdx' rulePrefix'
      majorArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    ⟨w3, .needIotaCert recTy ctorTy recArgBase majorIdx' rulePrefix'
      majorArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB, none⟩
  | _ =>
    ⟨restoreWmStacks w3 outerAB outerPB, .fallback, none⟩

/-- Pure metadata pre-check for `DefEq.structEta` (kept out of `tryProofIrrelOrUnitKhm` to bound ANF size). -/
def structEtaMetaOk (a : ConIxArena) (taskLimit ctorCid structCid hX hT arX arT : UInt32) : Bool :=
  let cs := a.env.consts
  let pt := a.env.projTbls
  let tblIdx := cs.aux1At structCid
  let ti := tblIdx.toNat
  let ptCtor := (pt.ctorCid.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let cnP := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let cnF := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
  let rawIndTy := cs.typeIdAt structCid
  cs.isVisibleAt ctorCid taskLimit && cs.isVisibleAt structCid taskLimit &&
  cmetaKind (cs.meta0At ctorCid) == ckindCtor &&
  cmetaKind (cs.meta0At structCid) == ckindInd &&
  (cs.aux0At structCid &&& indCapEta) != (0 : UInt32) &&
  tblIdx != (0 : UInt32) && Nat.blt ti pt.structCid.size &&
  ptCtor == ctorCid &&
  hi16 (cs.aux0At ctorCid) == cnP && lo16 (cs.aux0At ctorCid) == cnF &&
  u32Lt (0 : UInt32) cnF &&
  arT == cnP && u32Le cnP arX && arX - cnP == cnF &&
  Nat.beq (a.exprConstLvlCount hT) nLvls &&
  Nat.beq (a.exprConstLvlCount hX) nLvls &&
  rawIndTy != nullHandle

/-- Pure metadata pre-check for `DefEq.structUnit` (kept out of `tryProofIrrelOrUnitKhm` to bound ANF size). -/
def structUnitMetaOk (a : ConIxArena) (taskLimit structCid hT : UInt32) : Bool :=
  let cs := a.env.consts
  let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
  let rawIndTy := cs.typeIdAt structCid
  structCid != cidPUnit && cs.isVisibleAt structCid taskLimit &&
  cmetaKind (cs.meta0At structCid) == ckindInd &&
  (cs.aux0At structCid &&& indCapUnitLike) != (0 : UInt32) &&
  Nat.beq (a.exprConstLvlCount hT) nLvls &&
  rawIndTy != nullHandle

/-! ## Helper Queries for Lazy-Delta Hint Ordering & Head Inspection -/

/-- Unwind an expression to its head without mutating `WmArea`. -/
def getAppHeadLoop (a : ConIxArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if a.exprTag e == etagApp then getAppHeadLoop a fuel (a.exprArg0 e) (n + 1)
    else (e, n)

/-- Compare two reducibility hints (`abbrev > regular(higher) > regular(lower) > opaque`).
Returns `1` if `a` strictly more eager than `b`, `2` if `b` strictly more eager than `a`,
`0` if equal (both unfoldable at same level or neither unfoldable). -/
def cmpHeadHint (w : ConIxWorker) (e1 e2 : ExprId) : UInt32 :=
  let (h1, _) := getAppHeadLoop w.arena 256 e1 0
  let (h2, _) := getAppHeadLoop w.arena 256 e2 0
  let cs := w.arena.env.consts
  let getRank (h : ExprId) : Bool × UInt32 × UInt32 :=
    if !isConstTag (w.arena.exprTag h) then (false, 0, 0)
    else
      let cid := w.arena.exprArg0 h
      if !cs.isVisibleAt cid w.taskLimit then (false, 0, 0)
      else
        let m0 := cs.meta0At cid
        if cmetaKind m0 != ckindDefn || !cmetaCanUnfold m0 || cs.valAt cid == nullHandle then
          (false, 0, 0)
        else
          let hk := cmetaHintKind m0
          if hk == hintAbbrev then (true, 2, 0)
          else if hk == hintRegular then (true, 1, cs.aux0At cid)
          else (true, 0, 0)
  let (u1, k1, ht1) := getRank h1
  let (u2, k2, ht2) := getRank h2
  if !u1 && !u2 then 0
  else if u1 && !u2 then 1
  else if !u1 && u2 then 2
  else if u32Lt k2 k1 then 1
  else if u32Lt k1 k2 then 2
  else if k1 == (1 : UInt32) then
    if u32Lt ht2 ht1 then 1
    else if u32Lt ht1 ht2 then 2
    else 0
  else 0

/-- Check whether `e`'s constant head is an unfoldable definition at `w.taskLimit`. -/
def isUnfoldableExpr (w : ConIxWorker) (e : ExprId) : Bool :=
  let (h, _) := getAppHeadLoop w.arena 256 e 0
  if !isConstTag (w.arena.exprTag h) then false
  else
    let cid := w.arena.exprArg0 h
    let cs := w.arena.env.consts
    if !cs.isVisibleAt cid w.taskLimit then false
    else
      let m0 := cs.meta0At cid
      cmetaKind m0 == ckindDefn && cmetaCanUnfold m0 && cs.valAt cid != nullHandle &&
        Nat.beq (w.arena.exprConstLvlCount h) (cmetaNumLvls m0).toNat

/-- Unfold head definition of an application `c.{us} a_0 ... a_{k-1}` once (`Red.delta`),
preserving all arguments on `WmArea.argStack`. Returns `notFound32` if not unfoldable.
Memoizes level-instantiated constant bodies `(head -> instVal)` in `w.deltaC` via `wmDelta`! -/
@[inline] def unfoldHeadAfterDelta : WmState → ScopedFVarTable → EpochMap32 → EpochMap32 →
    EpochMap32 → EpochMap32 → EpochMap64 → EpochMap64 → UInt32 → UInt32 → ExprId →
    ConIxWorker × ExprId
  | ⟨ar1, wmD, rwc1, dc1, ic1, ll1, ep0, tl0, tc0, mrl1⟩,
    fv0, wcc0, wc0, inf0, iio0, deq0, dfc0, te0, aBase, body =>
  if body == notFound32 || isSentinel32 body then
    (⟨ar1, wmD.setArgSp aBase, fv0, wcc0, wc0, rwc1, dc1, ic1, inf0, iio0, deq0, dfc0, ll1, ep0, te0, tl0, tc0, mrl1⟩, body)
  else
    let (a1, wm2, rebuilt) := rebuildArgsLoop aBase ep0 1024 ar1 wmD body
    (⟨a1, wm2, fv0, wcc0, wc0, rwc1, dc1, ic1, inf0, iio0, deq0, dfc0, ll1, ep0, te0, tl0, tc0, mrl1⟩, rebuilt)

def unfoldHeadOnce : ConIxWorker → ExprId → ConIxWorker × ExprId
  | ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, e =>
  let aBase := wm0.argSp
  let (wm1, head, ok) := unwindAppToStackLoop ar0 1024 wm0 e
  if !ok || !isConstTag (ar0.exprTag head) then
    (⟨ar0, wm1.setArgSp aBase, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, notFound32)
  else
    let (st1, body) := wmDelta ⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ head 1024
    unfoldHeadAfterDelta st1 fv0 wcc0 wc0 inf0 iio0 deq0 dfc0 te0 aBase body

/-- Check whether `e` is a `Sort u` whose level `u` is semantically `AlwaysZero` (`Prop`). -/
@[inline] def isPropSort (a : ConIxArena) (e : ExprId) : Bool :=
  a.exprTag e == etagSort && a.lvlIsAlwaysZero (a.exprArg0 e)

/-- Canonical ordered 60-bit key for symmetric `DefEq` memo lookups (`packPair30`). -/
@[inline] def packDefEqKey (a b : ExprId) : UInt64 :=
  if u32Le a b then packPair30 a b else packPair30 b a

/-- Prefix-visibility & `maxReadLim` gate for `DefEq.proofFast` (`isProofFastExpr`):
* 1-bit fast reject when `!isProofFastExpr` (zero overhead on non-proofs),
* `etagLam` (`pwCodeAlways`) and `∀`-Prop `etagFVar` proofs depend on zero constants (`reqLim = 0`),
* constant-headed proofs (and `etagFVar` proofs whose domain is a constant application)
  verify `isVisibleAt cid taskLimit` and record `declLimitAt cid + 1`
  so out-of-order `defeqC` cache entries can never poison earlier declarations! -/
def checkProofFastVisible (w : ConIxWorker) (e : ExprId) : ConIxWorker × Bool :=
  if !isProofFastExpr w.arena e then (w, false)
  else if w.arena.exprTag e == etagLam then (w, true)
  else
    let (h, _) := getAppHeadLoop w.arena 256 e 0
    let ht := w.arena.exprTag h
    if ht == etagFVar then
      let dom := w.arena.exprArg1 h
      let dt := w.arena.exprTag dom
      if dt == etagForallE && w.arena.exprPwCode dom == pwCodeAlways then (w, true)
      else
        let (dh, _) := getAppHeadLoop w.arena 256 dom 0
        if isConstTag (w.arena.exprTag dh) then
          let dcid := w.arena.exprArg0 dh
          let cs := w.arena.env.consts
          if !cs.isVisibleAt dcid w.taskLimit then (w, false)
          else (w.noteReadLim (cs.declLimitAt dcid + (1 : UInt32)), true)
        else (w, false)
    else if isConstTag ht then
      let cid := w.arena.exprArg0 h
      let cs := w.arena.env.consts
      if !cs.isVisibleAt cid w.taskLimit then (w, false)
      else (w.noteReadLim (cs.declLimitAt cid + (1 : UInt32)), true)
    else (w, false)

/-- Push `numParams` structure parameters from `wm.argStack` onto `wm.envExprs` for `Infer.proj`. -/
def pushProjParamsLoop (numParams : Nat) : Nat → Nat → WmArea → WmArea × Bool
  | 0, _, wm => (wm, true)
  | rem + 1, j, wm =>
    if Nat.ble numParams j then (wm, true)
    else
      let pArg := wm.argAt (wm.argSp - (1 : UInt32) - UInt32.ofNat j)
      let (wm', ok) := wm.pushEnv pArg
      if !ok then (wm', false) else pushProjParamsLoop numParams rem (j + 1) wm'

/-- Post-`wmInstLevelsCached` tail of `inferProjFinish` (keeps `stB` pattern-matched cleanly
for zero runtime overhead and tiny proof terms). -/
@[inline] def inferProjAfterInst :
    WmState → ScopedFVarTable → EpochMap32 → EpochMap32 → EpochMap32 → EpochMap32 →
    EpochMap64 → EpochMap64 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Nat →
    ConIxWorker × ExprId
  | ⟨arB, wmB, rwcB, dcB, icB, llB, epB, tlB, tcB, mrlB⟩,
    fv0, wcc0, wc0, inf0, iio0, deq0, dfc0, te0, argBase, numParams, sub, instBody, fInst =>
  if isSentinel32 instBody then
    (⟨arB, wmB.setArgSp argBase, fv0, wcc0, wc0, rwcB, dcB, icB, inf0, iio0, deq0, dfc0, llB, epB, te0, tlB, tcB, mrlB⟩, fallbackSentinel32)
  else
    -- Push `p_0, ..., p_{nP-1}` then `sub` onto `wm.envExprs` so `bvar 0 = sub`,
    -- `bvar (nP - k) = p_k` (exact match with `ProjEntry.typeAt`!)
    let envBase := wmB.envSp
    let (wm4, okP) := pushProjParamsLoop numParams.toNat numParams.toNat 0 wmB
    let (wm5, okS) := if okP then wm4.pushEnv sub else (wm4, false)
    if !okS then
      (⟨arB, (wm5.setEnvSp envBase).setArgSp argBase, fv0, wcc0, wc0, rwcB, dcB, icB, inf0, iio0, deq0, dfc0, llB, epB, te0, tlB, tcB, mrlB⟩, fallbackSentinel32)
    else
      let envLen := numParams + (1 : UInt32)
      let (ar3, resTy) := wmInstEnv wm5 envBase envLen epB fInst arB (0 : UInt32) instBody
      (⟨ar3, (wm5.setEnvSp envBase).setArgSp argBase, fv0, wcc0, wc0, rwcB, dcB, icB, inf0, iio0, deq0, dfc0, llB, epB, te0, tlB, tcB, mrlB⟩, resTy)

/-- Guard + level-instantiation stage of `inferProjFinish` (keeps each stage tiny for
zero runtime overhead (`@[inline]`) and `< 2 GiB` kernel proof checking). -/
@[inline] def inferProjGuardAndInst (ar0 : ConIxArena) (wm2 : WmArea)
    (fv0 : ScopedFVarTable) (wcc0 wc0 rwc0 dc0 : EpochMap32) (ic0 : EpochMap64)
    (inf0 iio0 : EpochMap32) (deq0 dfc0 ll0 : EpochMap64)
    (ep0 te0 tl0 tc0 mrl0 argBase lvlBase numParams numLvls sHead fieldIdx sub : UInt32)
    (ti fLvl fBody fInst : Nat) : ConIxWorker × ExprId :=
  let pt := ar0.env.projTbls
  let structSort := (pt.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let pF :=
    if !ar0.lvlIsAlwaysZero structSort then (ar0, true)
    else
      let gIdx := ((pt.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
      let gLvl := (pt.guards.getD gIdx (0 : UInt32)) ||| (0 : UInt32)
      let pG := lvlInstFromBufGo wm2 lvlBase numLvls ep0 fLvl ar0 gLvl
      if isSentinel32 pG.2 then (pG.1, false) else (pG.1, pG.1.lvlIsAlwaysZero pG.2)
  if !pF.2 then
    (⟨pF.1, (wm2.setLvlSp lvlBase).setArgSp argBase, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, fallbackSentinel32)
  else
    let bIdx := ((pt.bodyStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
    let rawBody := (pt.bodies.getD bIdx nullHandle) ||| (0 : UInt32)
    let pB := wmInstLevelsCached ⟨pF.1, wm2.setLvlSp lvlBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ sHead rawBody numLvls.toNat fBody
    inferProjAfterInst pB.1 fv0 wcc0 wc0 inf0 iio0 deq0 dfc0 te0 argBase numParams sub pB.2 fInst

/-- Non-recursive post-`whnf` tail of `inferCoreKhm` (`etagProj`), parameterized by fuel
for Track 3 (`FastSound.lean`) with zero runtime overhead (`@[inline]`). -/
@[inline] def inferProjFinish : ConIxWorker → ExprId → ExprId → ExprId → ExprId →
    Nat → Nat → Nat → Nat → Nat → ConIxWorker × ExprId
  | ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩,
    structCid, fieldIdx, sub, te, ti, fUnw, fLvl, fBody, fInst =>
  if !ar0.isClosedExact te || !ar0.isClosedExact sub then
    (⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, fallbackSentinel32)
  else
  let pt := ar0.env.projTbls
  let argBase := wm0.argSp
  let (wm1, sHead, okU) := unwindAppToStackLoop ar0 fUnw wm0 te
  if !okU then (⟨ar0, wm1.setArgSp argBase, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, fallbackSentinel32)
  else
    let numParams := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
    let numLvls := (pt.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)
    let arity := wm1.argSp - argBase
    let ht := ar0.exprTag sHead
    if !isConstTag ht || ar0.exprArg0 sHead != structCid ||
        arity != numParams ||
        !Nat.beq (ar0.exprConstLvlCount sHead) numLvls.toNat then
      (⟨ar0, wm1.setArgSp argBase, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, fallbackSentinel32)
    else
      let lvlBase := wm1.lvlSp
      let (wm2, okL) := pushConstLvlsLoop ar0 sHead numLvls.toNat numLvls.toNat 0 wm1
      if !okL then (⟨ar0, (wm2.setLvlSp lvlBase).setArgSp argBase, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩, fallbackSentinel32)
      else
        inferProjGuardAndInst ar0 wm2 fv0 wcc0 wc0 rwc0 dc0 ic0 inf0 iio0 deq0 dfc0 ll0
          ep0 te0 tl0 tc0 mrl0 argBase lvlBase numParams numLvls sHead fieldIdx sub ti fLvl fBody fInst

/-- O(1) stuck-app bypass: returns `true` iff `e` is guaranteed already in WHNF
(at `doDelta`), avoiding `whnfC` lookup/insert, `argStack` unwind, and `rebuildArgsLoop` `mkApp`s! -/
@[inline] def isAppAlreadyWhnf (w : ConIxWorker) (doDelta : Bool) (e : ExprId) : Bool :=
  let (h, _) := getAppHeadLoop w.arena 256 e 0
  let ht := w.arena.exprTag h
  if ht == etagFVar || ht == etagSort || ht == etagForallE || isNatTag ht || ht == etagStrLit then true
  else if isConstTag ht then
    let cid := w.arena.exprArg0 h
    if cid == cidNatSucc || (u32Le cidNatPred cid && u32Le cid cidNatBle) then false
    else
      let m0 := w.arena.env.consts.meta0At cid
      let k := cmetaKind m0
      if k == ckindRec then false
      else if doDelta && k == ckindDefn && cmetaCanUnfold m0 then false
      else true
  else false

/-- Check whether `e`'s application head is an `etagProj` (used for lazy cheap-proj retry). -/
@[inline] def hasProjHead (a : ConIxArena) (e : ExprId) : Bool :=
  let (h, _) := getAppHeadLoop a 256 e 0
  a.exprTag h == etagProj

/-- Recursive structural equality for stuck `proj` chains (handles nested `proj (proj ...)`
and Env↔Scratch handle identity so `tryProofIrrelOrUnitKhm` never loops on stuck projections!). -/
def projTermSame (a : ConIxArena) : Nat → ExprId → ExprId → Bool
  | 0, x, y => x == y
  | fuel + 1, x, y =>
    if x == y then true
    else
      let tx := a.exprTag x
      if tx != a.exprTag y then false
      else if tx == etagProj then
        a.exprArg0 x == a.exprArg0 y &&
        a.extra0At (a.exprArg1 x) == a.extra0At (a.exprArg1 y) &&
        projTermSame a fuel (a.extra1At (a.exprArg1 x)) (a.extra1At (a.exprArg1 y))
      else if tx == etagApp then
        projTermSame a fuel (a.exprArg0 x) (a.exprArg0 y) &&
        projTermSame a fuel (a.exprArg1 x) (a.exprArg1 y)
      else false

/-- Check whether a `proj`-headed expression before and after `whnf` is still the exact same stuck term. -/
@[inline] def projHeadUnchanged (a : ConIxArena) (orig cur : ExprId) : Bool :=
  projTermSame a 256 orig cur

/-- O(1) stuck-`proj` bypass: if `sub` cannot reduce to a constructor at `doDelta`,
then `proj S i sub` is already in WHNF — return original `e` without allocating a fresh `mkProj`! -/
@[inline] def isProjAlreadyWhnf (w : ConIxWorker) (doDelta : Bool) (e : ExprId) : Bool :=
  let sub := w.arena.extra1At (w.arena.exprArg1 e)
  let st := w.arena.exprTag sub
  if st == etagFVar || st == etagSort || st == etagForallE || st == etagLam ||
      isNatTag st || st == etagStrLit then true
  else if isConstTag st then
    let cid := w.arena.exprArg0 sub
    let m0 := w.arena.env.consts.meta0At cid
    let k := cmetaKind m0
    k != ckindCtor && k != ckindRec && !(doDelta && k == ckindDefn && cmetaCanUnfold m0)
  else if st == etagApp then
    let (h, _) := getAppHeadLoop w.arena 256 sub 0
    let ht := w.arena.exprTag h
    if ht == etagFVar || ht == etagSort || ht == etagForallE || isNatTag ht || ht == etagStrLit then true
    else if isConstTag ht then
      let cid := w.arena.exprArg0 h
      if cid == cidNatSucc || (u32Le cidNatPred cid && u32Le cid cidNatBle) then false
      else
        let m0 := w.arena.env.consts.meta0At cid
        let k := cmetaKind m0
        k != ckindCtor && k != ckindRec && !(doDelta && k == ckindDefn && cmetaCanUnfold m0)
    else false
  else false

/-- O(1) conservative check that `e` is definitely NOT a `Prop` proof (skipping expensive
`isProofSlowKhm` double-`infer` on `Sort`/`∀`/`Nat`/`String`/non-Prop `λ`/non-Prop const apps!). -/
@[inline] def isNeverProofFast (a : ConIxArena) (e : ExprId) : Bool :=
  let t := a.exprTag e
  if t == etagSort || t == etagForallE || isNatTag t || t == etagStrLit then true
  else if t == etagLam then a.exprPwCode e == pwCodeNever
  else if isConstTag t then
    (cmetaPropFlags (a.env.consts.meta0At (a.exprArg0 e)) &&& pflagNeverProp) != (0 : UInt32)
  else if t == etagApp then
    let (h, _) := getAppHeadLoop a 256 e 0
    if isConstTag (a.exprTag h) then
      (cmetaPropFlags (a.env.consts.meta0At (a.exprArg0 h)) &&& pflagNeverProp) != (0 : UInt32)
    else false
  else false

/-- O(arity) stackless check whether `e` is a saturated application of a visible `ckindCtor`
with at least one field (`0 < cnF`) — cheap prefilter for `DefEq.structEta` direction selection. -/
@[inline] def isSatCtorAppHead (w : ConIxWorker) (e : ExprId) : Bool :=
  let (h, ar) := getAppHeadLoop w.arena 256 e 0
  if isConstTag (w.arena.exprTag h) then
    let cid := w.arena.exprArg0 h
    let cs := w.arena.env.consts
    if cs.isVisibleAt cid w.taskLimit && cmetaKind (cs.meta0At cid) == ckindCtor then
      let aux0 := cs.aux0At cid
      let cnP := (hi16 aux0).toNat
      let cnF := (lo16 aux0).toNat
      Nat.blt 0 cnF && Nat.beq ar (cnP + cnF)
    else false
  else false

/-- Select `DefEq.structEta` orientation (`1` = `a` ctor vs non-ctor `b`, `2` = `b` ctor vs non-ctor `a`, `0` = skip).
Skipping when BOTH sides are saturated constructors prevents redundant exponential `mkProj` re-expansion
after `trySameConstSpineKhm` has already compared same-ctor spines (and a single-ctor structure has only 1 ctor). -/
@[inline] def pickStructEtaDir (w : ConIxWorker) (a b : ExprId) : UInt32 :=
  let ca := isSatCtorAppHead w a
  let cb := isSatCtorAppHead w b
  if ca && !cb then (1 : UInt32)
  else if cb && !ca then (2 : UInt32)
  else (0 : UInt32)

/-- Push `mkProj structCid (rem - 1) b`, ..., `mkProj structCid 0 b` onto `wm.argStack` so
`proj_j` sits at `pBase + cnF - 1 - j` (matching `checkArgSlicesDefEq` descending order). -/
def pushEtaProjsLoop (structCid : ConstId) (b : ExprId) (epoch : UInt32) :
    Nat → ConIxArena → WmArea → ConIxArena × WmArea × Bool
  | 0, a, wm => (a, wm, true)
  | rem + 1, a, wm =>
    let (a1, pj) := a.mkProj structCid (UInt32.ofNat rem) b epoch
    if isSentinel32 pj then (a1, wm, false)
    else
      let (wm1, okP) := wm.pushArg pj
      if !okP then (a1, wm1, false)
      else pushEtaProjsLoop structCid b epoch rem a1 wm1

@[inline] abbrev ConIxWorker.withPushEtaProjs (w : ConIxWorker) (structCid y : ExprId) (n : Nat) :
    ConIxWorker × Bool :=
  let ar := w.arena; let wm := w.wm; let fv := w.fvars
  let wcc := w.whnfCoreC; let wc := w.whnfC; let rwc := w.rawWhnfC; let dc := w.deltaC
  let ic := w.instC; let inf := w.inferC; let iio := w.inferIOC; let deq := w.defeqC
  let dfc := w.defeqFailC; let ll := w.lvlLeqC
  let ep := w.curEpoch; let te := w.taskEpoch; let tl := w.taskLimit; let tc := w.taskCaps; let mrl := w.maxReadLim
  let (arP, wmP, ok) := pushEtaProjsLoop structCid y ep n ar wm
  (⟨arP, wmP, fv, wcc, wc, rwc, dc, ic, inf, iio, deq, dfc, ll, ep, te, tl, tc, mrl⟩, ok)

/-- Check `IxCK.Kernel.Rules.natAddTyOk` on `cidNatAdd` at `taskLimit`:
level-monomorphic unfoldable `ckindDefn` of type `Nat → Nat → Nat` with outer binder `pwCode == pwCodeNever`. -/
@[inline] def isNatAddTyOk (w : ConIxWorker) : Bool :=
  let cs := w.arena.env.consts
  if !cs.isVisibleAt cidNatAdd w.taskLimit then false
  else
    let m0 := cs.meta0At cidNatAdd
    if cmetaKind m0 != ckindDefn || !cmetaCanUnfold m0 ||
        cs.valAt cidNatAdd == nullHandle || cmetaNumLvls m0 != (0 : UInt32) then false
    else
      let ty := cs.typeIdAt cidNatAdd
      if ty == nullHandle || w.arena.exprTag ty != etagForallE || w.arena.exprPwCode ty != pwCodeNever then false
      else
        let d1 := w.arena.exprArg0 ty
        let b1 := w.arena.exprArg1 ty
        if w.arena.exprTag d1 != etagConst0 || w.arena.exprArg0 d1 != cidNat ||
            w.arena.exprTag b1 != etagForallE then false
        else
          let d2 := w.arena.exprArg0 b1
          let c := w.arena.exprArg1 b1
          w.arena.exprTag d2 == etagConst0 && w.arena.exprArg0 d2 == cidNat &&
          w.arena.exprTag c == etagConst0 && w.arena.exprArg0 c == cidNat

/-- Match `IxCK.Kernel.Rules.natOffsetOf` directly on `ConIxArena` (returns `(status, base, k, usedAdd)`,
where `status = 0` is exact `none` (even after `zeta`), `1` is exact `some`, `2` is bailout
(fuel exhausted or `letE` obstructs head classification), and `base == nullHandle` encodes `0`). -/
def natOffsetOfArena (a : ConIxArena) : Nat → ExprId → UInt32 × ExprId × Nat × Bool
  | 0, _ => ((2 : UInt32), nullHandle, 0, false)
  | fuel + 1, e =>
    let t := a.exprTag e
    if isNatTag t then
      ((1 : UInt32), nullHandle, a.exprNatVal e, false)
    else if t == etagLetE then
      ((2 : UInt32), nullHandle, 0, false)
    else if t == etagApp then
      let fn := a.exprArg0 e
      let arg := a.exprArg1 e
      let ft := a.exprTag fn
      if ft == etagLetE then
        ((2 : UInt32), nullHandle, 0, false)
      else if isConstTag ft then
        let fcid := a.exprArg0 fn
        if fcid == cidNatSucc then
          let (stX, bX, kX, addX) := natOffsetOfArena a fuel arg
          if stX == (2 : UInt32) then ((2 : UInt32), nullHandle, 0, false)
          else if stX == (1 : UInt32) then ((1 : UInt32), bX, kX + 1, addX)
          else ((1 : UInt32), arg, 1, false)
        else if Nat.ble a.env.consts.size fcid.toNat then
          ((2 : UInt32), nullHandle, 0, false)
        else ((0 : UInt32), nullHandle, 0, false)
      else if ft == etagApp then
        let ff := a.exprArg0 fn
        let fft := a.exprTag ff
        let at_ := a.exprTag arg
        if fft == etagLetE || at_ == etagLetE then
          ((2 : UInt32), nullHandle, 0, false)
        else if isNatTag at_ && isConstTag fft then
          let ffcid := a.exprArg0 ff
          if ffcid == cidNatAdd then
            let x := a.exprArg1 fn
            let m := a.exprNatVal arg
            let (stX, bX, kX, _) := natOffsetOfArena a fuel x
            if stX == (2 : UInt32) then ((2 : UInt32), nullHandle, 0, false)
            else if stX == (1 : UInt32) then ((1 : UInt32), bX, kX + m, true)
            else ((1 : UInt32), x, m, true)
          else if Nat.ble a.env.consts.size ffcid.toNat then
            ((2 : UInt32), nullHandle, 0, false)
          else ((0 : UInt32), nullHandle, 0, false)
        else ((0 : UInt32), nullHandle, 0, false)
      else ((0 : UInt32), nullHandle, 0, false)
    else ((0 : UInt32), nullHandle, 0, false)

/-- Strict RFC-3629 UTF-8 byte-list validator + pure-`Nat` Unicode scalar decoder
(returns `some cps` iff `bs` is valid UTF-8 encoding `cps`, guaranteeing exact match with
`String.fromUTF8?` in `ConIxArena.strLitToString` and `Red.strLitFold`!). -/
def decodeValidUtf8Nat : List UInt8 → Option (List Nat)
  | [] => some []
  | b0 :: rest =>
    let n0 := b0.toNat
    if Nat.blt n0 0x80 then
      match decodeValidUtf8Nat rest with
      | some cs => some (n0 :: cs)
      | none => none
    else if Nat.ble 0xC2 n0 && Nat.ble n0 0xDF then
      match rest with
      | b1 :: rest1 =>
        let n1 := b1.toNat
        if Nat.ble 0x80 n1 && Nat.ble n1 0xBF then
          let cp := (n0 - 0xC0) * 64 + (n1 - 0x80)
          match decodeValidUtf8Nat rest1 with
          | some cs => some (cp :: cs)
          | none => none
        else none
      | [] => none
    else if Nat.ble 0xE0 n0 && Nat.ble n0 0xEF then
      match rest with
      | b1 :: b2 :: rest2 =>
        let n1 := b1.toNat; let n2 := b2.toNat
        if Nat.ble 0x80 n1 && Nat.ble n1 0xBF && Nat.ble 0x80 n2 && Nat.ble n2 0xBF then
          let cp := (n0 - 0xE0) * 4096 + (n1 - 0x80) * 64 + (n2 - 0x80)
          if Nat.ble 0x800 cp && (Nat.blt cp 0xD800 || Nat.ble 0xE000 cp) then
            match decodeValidUtf8Nat rest2 with
            | some cs => some (cp :: cs)
            | none => none
          else none
        else none
      | _ => none
    else if Nat.ble 0xF0 n0 && Nat.ble n0 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest3 =>
        let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
        if Nat.ble 0x80 n1 && Nat.ble n1 0xBF && Nat.ble 0x80 n2 && Nat.ble n2 0xBF &&
           Nat.ble 0x80 n3 && Nat.ble n3 0xBF then
          let cp := (n0 - 0xF0) * 262144 + (n1 - 0x80) * 4096 + (n2 - 0x80) * 64 + (n3 - 0x80)
          if Nat.ble 0x10000 cp && Nat.ble cp 0x10FFFF then
            match decodeValidUtf8Nat rest3 with
            | some cs => some (cp :: cs)
            | none => none
          else none
        else none
      | _ => none
    else none

def fastStrLitBytesLoop (a : ConIxArena) (isScr : Bool) (off len : Nat) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble len i then acc.reverse
    else fastStrLitBytesLoop a isScr off len rem (i + 1) (a.strByteAt isScr (off + i) :: acc)

/-- Check in O(N) with zero scratch allocations whether `listExpr` in `ConIxArena` denotes
exactly `List.cons.{0} Char (Char.ofNat cp_0) (... (List.nil.{0} Char))` for `cps`. -/
def matchCharListArena (a : ConIxArena) : List Nat → ExprId → Bool
  | [], e =>
    if a.exprTag e != etagApp then false
    else
      let fn := a.exprArg0 e
      let arg := a.exprArg1 e
      a.exprTag fn == etagConst1 && a.exprArg0 fn == cidListNil &&
      a.lvlIsAlwaysZero (a.exprArg1 fn) &&
      a.exprTag arg == etagConst0 && a.exprArg0 arg == cidChar
  | cp :: rest, e =>
    if a.exprTag e != etagApp then false
    else
      let e1 := a.exprArg0 e
      let tl := a.exprArg1 e
      if a.exprTag e1 != etagApp then false
      else
        let e2 := a.exprArg0 e1
        let chE := a.exprArg1 e1
        if a.exprTag e2 != etagApp || a.exprTag chE != etagApp then false
        else
          let cCons := a.exprArg0 e2
          let cChar := a.exprArg1 e2
          let cOfNat := a.exprArg0 chE
          let nE := a.exprArg1 chE
          if a.exprTag cCons == etagConst1 && a.exprArg0 cCons == cidListCons &&
             a.lvlIsAlwaysZero (a.exprArg1 cCons) &&
             a.exprTag cChar == etagConst0 && a.exprArg0 cChar == cidChar &&
             a.exprTag cOfNat == etagConst0 && a.exprArg0 cOfNat == cidCharOfNat &&
             isNatTag (a.exprTag nE) && Nat.beq (a.exprNatVal nE) cp then
            matchCharListArena a rest tl
          else false

/-- Zero-allocation O(N) check whether `otherExpr` is `strLitToConstructor (strLitToString strExpr)`
(sound by `Red.strLitFold` whenever `capsHasStr` holds!). -/
def strLitMatchesOfList (a : ConIxArena) (strExpr otherExpr : ExprId) : Bool :=
  if a.exprTag strExpr != etagStrLit || a.exprTag otherExpr != etagApp then false
  else
    let fn := a.exprArg0 otherExpr
    let arg := a.exprArg1 otherExpr
    if a.exprTag fn != etagConst0 || a.exprArg0 fn != cidStringOfList then false
    else
      let h := a.exprArg0 strExpr
      let len := (a.exprArg1 strExpr).toNat
      let off := (a.strOffAt h).toNat
      let bs := fastStrLitBytesLoop a (isScratchHandle h) off len len 0 []
      match decodeValidUtf8Nat bs with
      | some cps => matchCharListArena a cps arg
      | none => false

/-- First-order `DefEq.natOffset` preparation helper (`@[inline]`, zero closure allocation!):
returns `(wN1', baExpr, bbExpr, ready)` where `ready = true` iff both `a1, b1` match the same
offset `k`, `needAdd → isNatAddTyOk`, and `(baExpr, bbExpr)` are valid base handles! -/
@[inline] def defEqNatOffsetPrep (w2b : ConIxWorker) (a1 b1 : ExprId) :
    ConIxWorker × ExprId × ExprId × Bool :=
  if capsHasNat w2b.taskCaps && w2b.arena.env.consts.isVisibleAt cidNatSucc w2b.taskLimit &&
      Nat.blt cidNatAdd.toNat w2b.arena.env.consts.size then
    let (stA, bA, kA, addA) := natOffsetOfArena w2b.arena 64 a1
    if stA != (1 : UInt32) then (w2b, nullHandle, nullHandle, false)
    else
      let (stB, bB, kB, addB) := natOffsetOfArena w2b.arena 64 b1
      if stB != (1 : UInt32) || !Nat.beq kA kB then (w2b, nullHandle, nullHandle, false)
      else
        let needAdd := addA || addB
        if needAdd && !isNatAddTyOk w2b then (w2b, nullHandle, nullHandle, false)
        else
          let wN0 := w2b.noteReadLim (w2b.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
          let wN1 := if needAdd then wN0.noteReadLim (wN0.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)) else wN0
          let ar0 := wN1.arena; let wm0 := wN1.wm; let fv0 := wN1.fvars
          let wcc0 := wN1.whnfCoreC; let wc0 := wN1.whnfC; let rwc0 := wN1.rawWhnfC; let dc0 := wN1.deltaC
          let ic0 := wN1.instC; let inf0 := wN1.inferC; let iio0 := wN1.inferIOC; let deq0 := wN1.defeqC
          let dfc0 := wN1.defeqFailC; let ll0 := wN1.lvlLeqC
          let ep0 := wN1.curEpoch; let te0 := wN1.taskEpoch; let tl0 := wN1.taskLimit; let tc0 := wN1.taskCaps; let mrl0 := wN1.maxReadLim
          let (arA, baExpr) := if bA == nullHandle then ar0.mkNatLit 0 ep0 else (ar0, bA)
          let (arB, bbExpr) := if bB == nullHandle then arA.mkNatLit 0 ep0 else (arA, bB)
          let wN2 : ConIxWorker := ⟨arB, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
          if isSentinel32 baExpr || isSentinel32 bbExpr then (wN2, nullHandle, nullHandle, false)
          else (wN2, baExpr, bbExpr, true)
  else (w2b, nullHandle, nullHandle, false)

/-! ## Core Mutual Engine (`whnfKhm`, `inferKhm`, `inferSpineKhm`, `defEqKhm`) -/

mutual

/-- Certified Krivine Head Machine reduction (`whnfCore` when `doDelta = false`,
full `whnf` when `doDelta = true`), handling `.needBeta`, `.needProjCert`, and
`.needIotaCert` directly via `inferKhm .io` + `defEqKhm` inside the mutual SCC. -/
def whnfKhm (fuel : Nat) (doDelta : Bool) (w : ConIxWorker) (e : ExprId) :
    ConIxWorker × ExprId :=
  match fuel with
  | 0 => (w, fallbackSentinel32)
  | fuel' + 1 =>
    if !isValidHandle32 e || w.arena.isScratchFull then (w, fallbackSentinel32)
    else
      -- Fast leaf & stuck-app bypass: zero `whnfC` pollution, zero `rebuildArgsLoop` `mkApp`!
      let t := w.arena.exprTag e
      if t == etagSort || t == etagFVar || t == etagForallE || t == etagLam ||
          isNatTag t || t == etagStrLit then
        (w, e)
      else if t == etagBVar then
        (w, fallbackSentinel32)
      else if !doDelta && isConstTag t then
        (w, e)
      else if t == etagApp && isAppAlreadyWhnf w doDelta e then
        (w, e)
      else if t == etagProj && isProjAlreadyWhnf w doDelta e then
        (w, e)
      else
        let hit :=
          if doDelta then w.whnfC.getHit e w.curEpoch w.taskLimit w.taskCaps
          else w.whnfCoreC.getHit e w.curEpoch w.taskLimit w.taskCaps
        if hit.isHit then
          (w.noteReadLim hit.reqLim, hit.val)
        else
          let savedLim := w.maxReadLim
          let aBase := w.wm.argSp
          let pBase := w.wm.projSp
          let w0 := { w with maxReadLim := (0 : UInt32) }
          let (w1, out) := whnfResumeLoop fuel' doDelta w0 e aBase pBase
          if isSentinel32 out then
            ({ w1 with
               wm := (w1.wm.setArgSp aBase).setProjSp pBase
               maxReadLim := u32Max savedLim w1.maxReadLim }, out)
          else
            let subReq := w1.maxReadLim
            let w2 :=
              if doDelta then w1.insertWhnfC e out subReq savedLim
              else w1.insertWhnfCoreC e out subReq savedLim
            (w2, out)
termination_by structural fuel

/-- Resumable Krivine Head Machine certification loop (handles `Red.beta`, `Red.proj`,
and `Red.iota` certification obligations returned by `Machine.wmRunLoop`). -/
def whnfResumeLoop (fuel : Nat) (doDelta : Bool) (w : ConIxWorker) (cur : ExprId)
    (argBase projBase : UInt32) : ConIxWorker × ExprId :=
  match fuel with
  | 0 => (restoreWmStacks w argBase projBase, fallbackSentinel32)
  | fuel' + 1 =>
    let ⟨w1, stepRes⟩ := w.runWmRunLoop fuel' doDelta true cur argBase projBase
    let res : ResolveIotaRes :=
      match stepRes with
      | .needIotaMajorWhnf recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop outerAB outerPB =>
        let (w2, majW) := whnfKhm fuel' true w1 majorRaw
        if isSentinel32 majW then ⟨restoreWmStacks w2 outerAB outerPB, WmStepRes.fallback, none⟩
        else resolveIotaAfterMajor w2 fuel' recHead majW recCid majorIdx rulePrefix
          needArgs numLvls recTop outerAB outerPB
      | other => ⟨w1, other, none⟩
    match res.step with
    | .done out =>
      match res.resumeAB with
      | some oAB => whnfResumeLoop fuel' doDelta res.w out oAB projBase
      | none => (res.w, out)
    | .fallback =>
      (restoreWmStacks res.w argBase projBase, fallbackSentinel32)
    | .needBeta ty body arg ab pb =>
      -- Certify `Red.beta`: `Infer .io arg ta ∧ DefEq ta ty`!
      let (w2, ta) := inferKhm fuel' true res.w arg
      if isSentinel32 ta then
        (restoreWmStacks w2 ab pb, fallbackSentinel32)
      else
        let (w3, okEq) := defEqKhm fuel' w2 ta ty
        if okEq != acceptVerdict32 then
          (restoreWmStacks w3 ab pb, fallbackSentinel32)
        else
          let (w3i, red) := w3.withWmInst1 1024 body arg
          if isSentinel32 red then
            (restoreWmStacks w3i ab pb, fallbackSentinel32)
          else
            whnfResumeLoop fuel' doDelta w3i red ab pb
    | .needProjCert ctorTy ctorArgBase ctorArgCount fieldVal outerAB outerPB =>
      -- Certify `Red.proj`: licensed telescope `Certs env d true ctorTy ctorArgs`!
      let (w2, okCerts) :=
        checkTelescopeCertsKhm fuel' res.w ctorTy ctorArgBase ctorArgCount (0 : UInt32)
      let w2p := setWorkerArgSp w2 w2.wm ctorArgBase
      if isSentinel32 okCerts then
        (restoreWmStacks w2p outerAB outerPB, fallbackSentinel32)
      else
        whnfResumeLoop fuel' doDelta w2p fieldVal outerAB outerPB
    | .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
        majorArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq outerAB outerPB =>
      -- Certify `Red.iota`: licensed `Certs` on `ctorTy` (returning `residual = piResidual`),
      -- optional parameter equality (`!paramsBlind`), optional index equality (`majorIdx != rulePrefix`),
      -- and licensed `Certs` on `recTy` (with prepared `majPrep`!).
      let recArgCount := majorIdx + (1 : UInt32)
      let majArgCount := ctorParams + nfields
      -- 1. Check `Certs env d true ctorTy majorArgs` & obtain `residual = piResidual ctorTy majorArgs`
      let (w2, residual) :=
        checkTelescopeCertsKhm fuel' res.w ctorTy majorArgBase majArgCount (0 : UInt32)
      if isSentinel32 residual then
        (restoreWmStacks w2 outerAB outerPB, fallbackSentinel32)
      else
        -- 2. Check optional parameter equality (`!paramsBlind`)
        let (w3, okP) :=
          if !needParamsEq then (w2, acceptVerdict32)
          else
            checkArgSlicesDefEq fuel' w2
              (majorArgBase - (1 : UInt32))
              (majorArgBase + majArgCount - (1 : UInt32))
              ctorParams.toNat 0
        if okP != acceptVerdict32 then
          (restoreWmStacks w3 outerAB outerPB, fallbackSentinel32)
        else
          -- 3. Check optional index equality (`majorIdx != rulePrefix`: `Eq.rec`, `Acc.rec`, `Nat.le.rec`, ...)
          let (w3i, okIdx) :=
            if !needIdxEq then (w3, acceptVerdict32)
            else
              let resBase := w3.wm.argSp
              let (w3u, resHead, okU) := w3.withUnwindApp 1024 residual
              let resArity := w3u.wm.argSp - resBase
              let idxCount := majorIdx - rulePrefix
              if !okU || !isConstTag (w3u.arena.exprTag resHead) || !u32Le ctorParams resArity || resArity - ctorParams != idxCount then
                (setWorkerArgSp w3u w3u.wm resBase, fallbackVerdict32)
              else
                let (wI, okI) :=
                  checkArgSlicesDefEq fuel' w3u
                    (w3u.wm.argSp - (1 : UInt32) - ctorParams)
                    (majorArgBase - (1 : UInt32) - rulePrefix)
                    idxCount.toNat 0
                (setWorkerArgSp wI wI.wm resBase, okI)
          if okIdx != acceptVerdict32 then
            (restoreWmStacks w3i outerAB outerPB, fallbackSentinel32)
          else
            -- 4. Check `Certs env d true recTy (recArgs[0..majorIdx-1] ++ [majPrep])` (`Rel.lean:352`)
            let (w4, recRes) :=
              checkTelescopeCertsKhm fuel' w3i recTy recArgBase recArgCount (0 : UInt32) majPrep
            if isSentinel32 recRes then
              (restoreWmStacks w4 outerAB outerPB, fallbackSentinel32)
            else
              -- Pop major args + consumed recursor args (`recArgBase`) and resume on `rhsApp`!
              whnfResumeLoop fuel' doDelta (setWorkerArgSp w4 w4.wm recArgBase) rhsApp outerAB outerPB
    | .needIotaMajorWhnf .. =>
      (restoreWmStacks res.w argBase projBase, fallbackSentinel32)
termination_by structural fuel

/-- Check telescope certificate `Certs env d licensed ty args` where `args` sit on
`wm.argStack` in reverse order (arg `0` at `argBase + argCount - 1`, arg `k` at
`argBase + argCount - 1 - k`). When `lastOverride != nullHandle`, the final slot
`k + 1 == argCount` uses `lastOverride` (used by `Red.iota` for prepared `majPrep`).
Returns the residual type `piResidual ty args` on success (non-sentinel `ExprId`), or
`fallbackSentinel32` on failure. Skips `.never` slots via `Certs.skip` when `licensed = true`! -/
def checkTelescopeCertsKhm (fuel : Nat) (w : ConIxWorker) (ty : ExprId)
    (argBase argCount k : UInt32) (lastOverride : ExprId := nullHandle)
    (licensed : Bool := true) : ConIxWorker × ExprId :=
  match fuel with
  | 0 => (w, fallbackSentinel32)
  | fuel' + 1 =>
    if u32Le argCount k then (w, ty)
    else if w.arena.exprTag ty != etagForallE then (w, fallbackSentinel32)
    else
      let dom := w.arena.exprArg0 ty
      let body := w.arena.exprArg1 ty
      let arg :=
        if lastOverride != nullHandle && k + (1 : UInt32) == argCount then lastOverride
        else w.wm.argAt (argBase + argCount - (1 : UInt32) - k)
      let pw := w.arena.exprPwCode ty
      if licensed && pw == pwCodeNever then
        let (w1, nextTy) := w.withWmInst1 1024 body arg
        if isSentinel32 nextTy then (w1, fallbackSentinel32)
        else checkTelescopeCertsKhm fuel' w1 nextTy argBase argCount (k + (1 : UInt32)) lastOverride licensed
      else
        let (w1, ta) := inferKhm fuel' true w arg
        if isSentinel32 ta then (w1, fallbackSentinel32)
        else
          let (w2, okEq) := defEqKhm fuel' w1 ta dom
          if okEq != acceptVerdict32 then (w2, fallbackSentinel32)
          else
            let (w3, nextTy) := w2.withWmInst1 1024 body arg
            if isSentinel32 nextTy then (w3, fallbackSentinel32)
            else checkTelescopeCertsKhm fuel' w3 nextTy argBase argCount (k + (1 : UInt32)) lastOverride licensed
termination_by structural fuel

/-- Pairwise `DefEq` on two `WmArea.argStack` slices of length `count` (descending from `top1`, `top2`). -/
def checkArgSlicesDefEq (fuel : Nat) (w : ConIxWorker) (top1 top2 : UInt32) (count i : Nat) :
    ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    if Nat.ble count i then (w, acceptVerdict32)
    else
      let a1 := w.wm.argAt (top1 - UInt32.ofNat i)
      let a2 := w.wm.argAt (top2 - UInt32.ofNat i)
      let (w1, ok) := defEqKhm fuel' w a1 a2
      if ok != acceptVerdict32 then (w1, fallbackVerdict32)
      else checkArgSlicesDefEq fuel' w1 top1 top2 count (i + 1)
termination_by structural fuel

/-- Reduce `ty` to `.sort u`, returning `u : LevelId` or `fallbackSentinel32`. -/
def ensureSortKhm (fuel : Nat) (w : ConIxWorker) (ty : ExprId) : ConIxWorker × LevelId :=
  match fuel with
  | 0 => (w, fallbackSentinel32)
  | fuel' + 1 =>
    if w.arena.exprTag ty == etagSort then (w, w.arena.exprArg0 ty)
    else
      let (w1, wTy) := whnfKhm fuel' true w ty
      if isSentinel32 wTy then (w1, fallbackSentinel32)
      else if w1.arena.exprTag wTy == etagSort then (w1, w1.arena.exprArg0 wTy)
      else (w1, fallbackSentinel32)
termination_by structural fuel

/-- **Lazy `(ExprId, EnvOff)` Application-Spine Telescope Walk (`inferSpineKhm`):**
Types `f a_0 ... a_{k-1}` where arguments sit on `wm.argStack[argBase .. argBase + k)`
(with `a_0` at `argBase + k - 1`), maintaining an open type closure `(curTy, envBase, envLen)`
on `wm.envExprs` so **zero** intermediate substituted `Π`-types are ever allocated! -/
def inferSpineWalkKhm (fuel : Nat) (isIO : Bool) (w : ConIxWorker)
    (curTy : ExprId) (argBase argCount k envBase envLen : UInt32) : ConIxWorker × ExprId :=
  match fuel with
  | 0 => ({ w with wm := (w.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
  | fuel' + 1 =>
    if u32Le argCount k then
      -- Materialize final result type ONCE!
      let ⟨w1, resTy⟩ := w.runWmInstEnv envBase envLen 1024 curTy
      ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, resTy)
    else
      -- Ensure `curTy` is an `etagForallE` (materializing & whnf-ing ONLY if not already syntactic `∀`!)
      let (w1, piTy, curEnvLen) :=
        if w.arena.exprTag curTy == etagForallE then (w, curTy, envLen)
        else
          let ⟨wMat0, matTy⟩ := w.runWmInstEnv envBase envLen 1024 curTy
          let wMat := { wMat0 with wm := wMat0.wm.setEnvSp envBase }
          if isSentinel32 matTy then (wMat, fallbackSentinel32, (0 : UInt32))
          else
            let (wW, wh) := whnfKhm fuel' true wMat matTy
            (wW, wh, (0 : UInt32))
      if isSentinel32 piTy || w1.arena.exprTag piTy != etagForallE then
        ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
      else
        let domRaw := w1.arena.exprArg0 piTy
        let codBody := w1.arena.exprArg1 piTy
        let pw := w1.arena.exprPwCode piTy
        let arg := w1.wm.argAt (argBase + argCount - (1 : UInt32) - k)
        if !w1.arena.isClosedExact arg then
          ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
        else
          -- `Infer.appSkip` at `.io` grade when `pw == pwCodeNever`, else `Infer.app`!
          let (w2, okArg) :=
            if isIO && pw == pwCodeNever then (w1, acceptVerdict32)
            else
              let ⟨wDom, domMat⟩ :=
                if curEnvLen == (0 : UInt32) || w1.arena.isClosedExact domRaw then ⟨w1, domRaw⟩
                else w1.runWmInstEnv envBase curEnvLen 1024 domRaw
              if isSentinel32 domMat then (wDom, fallbackVerdict32)
              else
                let (wA, ta) := inferKhm fuel' isIO wDom arg
                if isSentinel32 ta then (wA, fallbackVerdict32)
                else defEqKhm fuel' wA ta domMat
          if okArg != acceptVerdict32 then
            ({ w2 with wm := (w2.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
          else
            -- Advance telescope with ZERO `Π`-node allocation!
            if curEnvLen == (0 : UInt32) && w2.arena.isClosedExact codBody then
              inferSpineWalkKhm fuel' isIO w2 codBody argBase argCount (k + (1 : UInt32)) envBase (0 : UInt32)
            else
              let (w2p, okP) := w2.withPushEnv arg
              if !okP then
                ({ w2p with wm := (w2p.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
              else
                inferSpineWalkKhm fuel' isIO w2p
                  codBody argBase argCount (k + (1 : UInt32)) envBase (curEnvLen + (1 : UInt32))
termination_by structural fuel

/-- Bidirectional type inference (`inferKhm`, `.full` when `isIO = false`, `.io` when `isIO = true`).
Returns a valid type `ExprId` or `fallbackSentinel32` (never accepts ill-typed terms). -/
def inferKhm (fuel : Nat) (isIO : Bool) (w : ConIxWorker) (e : ExprId) :
    ConIxWorker × ExprId :=
  match fuel with
  | 0 => (w, fallbackSentinel32)
  | fuel' + 1 =>
    if !isValidHandle32 e || e == blankHandle || w.arena.isScratchFull then (w, fallbackSentinel32)
    else
      let hit :=
        if isIO then w.inferIOC.getHit e w.curEpoch w.taskLimit w.taskCaps
        else w.inferC.getHit e w.curEpoch w.taskLimit w.taskCaps
      if hit.isHit then
        (w.noteReadLim hit.reqLim, hit.val)
      else
        let savedLim := w.maxReadLim
        let w0 := { w with maxReadLim := (0 : UInt32) }
        let (w1, tyOut) := inferCoreKhm fuel' isIO w0 e
        if isSentinel32 tyOut then
          ({ w1 with maxReadLim := u32Max savedLim w1.maxReadLim }, tyOut)
        else
          let subReq := w1.maxReadLim
          let w2 :=
            if isIO then w1.insertInferIOC e tyOut subReq savedLim
            else w1.insertInferC e tyOut subReq savedLim
          (w2, tyOut)
termination_by structural fuel

/-- Uncached body of `inferKhm`, matching `IxCK.Kernel.Rules.Infer` constructor-for-constructor. -/
def inferCoreKhm (fuel : Nat) (isIO : Bool) (w : ConIxWorker) (e : ExprId) :
    ConIxWorker × ExprId :=
  match fuel with
  | 0 => (w, fallbackSentinel32)
  | fuel' + 1 =>
    let t := w.arena.exprTag e
    let a0 := w.arena.exprArg0 e
    let a1 := w.arena.exprArg1 e
    if t == etagSort then
      -- `Infer.sort`: `Sort u : Sort (succ u)` (NEVER `Prop : Prop`!)
      w.withMkLvlSuccSort a0
    else if t == etagFVar then
      -- `Infer.fvar`: must be active on `fvars.activeStack` and match recorded domain!
      if w.fvars.isActive a0 && w.fvars.domOf a0 == a1 then (w, a1)
      else (w, fallbackSentinel32)
    else if isConstTag t then
      -- `Infer.const`: strict prefix visibility `declLimit < taskLimit` & exact level arity!
      let cs := w.arena.env.consts
      if !cs.isVisibleAt a0 w.taskLimit then (w, fallbackSentinel32)
      else
        let m0 := cs.meta0At a0
        let nLvls := w.arena.exprConstLvlCount e
        let rawTy := cs.typeIdAt a0
        if rawTy == nullHandle || !Nat.beq nLvls (cmetaNumLvls m0).toNat then
          (w, fallbackSentinel32)
        else
          let w1 := w.noteReadLim (cs.declLimitAt a0 + (1 : UInt32))
          if Nat.beq nLvls 0 || !w1.arena.exprHasLP rawTy then (w1, rawTy)
          else
            let ⟨w2, instTy⟩ := w1.runWmInstLevelsCached e rawTy nLvls 1024
            (w2, instTy)
    else if isNatTag t then
      -- `Infer.natLit`: strictly gated on `capsHasNat taskCaps`!
      if !capsHasNat w.taskCaps || !w.arena.env.consts.isVisibleAt cidNat w.taskLimit then
        (w, fallbackSentinel32)
      else
        let w1 := w.noteReadLim (w.arena.env.consts.declLimitAt cidNat + (1 : UInt32))
        w1.withMkConst0 cidNat
    else if t == etagStrLit then
      -- `Infer.strLit`: strictly gated on `capsHasStr taskCaps`!
      if !capsHasStr w.taskCaps || !w.arena.env.consts.isVisibleAt cidString w.taskLimit then
        (w, fallbackSentinel32)
      else
        let w1 := w.noteReadLim (w.arena.env.consts.declLimitAt cidString + (1 : UInt32))
        w1.withMkConst0 cidString
    else if t == etagForallE then
      -- `Infer.forallE`: validate both sorts + `pwCode == lvlZeronessPwCode vLvl`!
      let pw := w.arena.exprPwCode e
      if !pwCodeValid pw then (w, fallbackSentinel32)
      else
        let (w1, st) := inferKhm fuel' isIO w a0
        if isSentinel32 st then (w1, fallbackSentinel32)
        else
          let (w2, uLvl) := ensureSortKhm fuel' w1 st
          if isSentinel32 uLvl then (w2, fallbackSentinel32)
          else
            let domIsProp := isTypeSortPropArena w2.arena a0
            let (w2o, _, bodyOpen) := w2.withOpenBinderInst1 1024 a0 a1 domIsProp
            if isSentinel32 bodyOpen then (w2o, fallbackSentinel32)
            else
              let (w3, sb) := inferKhm fuel' isIO w2o bodyOpen
              if isSentinel32 sb then
                ({ w3 with fvars := w3.fvars.closeBinder }, fallbackSentinel32)
              else
                let (w4, vLvl) := ensureSortKhm fuel' w3 sb
                let w5 := { w4 with fvars := w4.fvars.closeBinder }
                if isSentinel32 vLvl then (w5, fallbackSentinel32)
                else
                  let expectedPw := w5.arena.lvlZeronessPwCode vLvl
                  if pw != expectedPw then (w5, fallbackSentinel32)
                  else w5.withMkLvlIMaxSort uLvl vLvl
    else if t == etagLam then
      -- `Infer.lam`: full grade checks domain sort; validates codomain `pwCode` chain/leaf!
      let pw := w.arena.exprPwCode e
      if !pwCodeValid pw then (w, fallbackSentinel32)
      else
        let (w1, domOk, domIsProp) :=
          if isIO then (w, true, false)
          else
            let (wD, st) := inferKhm fuel' false w a0
            if isSentinel32 st then (wD, false, false)
            else
              let (wS, uLvl) := ensureSortKhm fuel' wD st
              if isSentinel32 uLvl then (wS, false, false)
              else (wS, true, isTypeSortPropArena wS.arena a0)
        if !domOk then (w1, fallbackSentinel32)
        else
          let (w1o, fvId, bodyOpen) := w1.withOpenBinderInst1 1024 a0 a1 domIsProp
          if isSentinel32 bodyOpen then (w1o, fallbackSentinel32)
          else
            let (w2, bt) := inferKhm fuel' isIO w1o bodyOpen
            if isSentinel32 bt then
              ({ w2 with fvars := w2.fvars.closeBinder }, fallbackSentinel32)
            else
              -- Validate `pwCode` (chain rule if `bodyOpen` is a `λ`, else sort of `bt`)
              let (w3, pwOk) :=
                if w2.arena.exprTag bodyOpen == etagLam then
                  (w2, pw == w2.arena.exprPwCode bodyOpen)
                else
                  let (wT, btt) := inferKhm fuel' true w2 bt
                  if isSentinel32 btt then (wT, false)
                  else
                    let (wV, vLvl) := ensureSortKhm fuel' wT btt
                    if isSentinel32 vLvl then (wV, false)
                    else (wV, pw == wV.arena.lvlZeronessPwCode vLvl)
              let w4 := { w3 with fvars := w3.fvars.closeBinder }
              if !pwOk then (w4, fallbackSentinel32)
              else w4.withAbstractForallE fvId 1024 a0 bt pw
    else if t == etagLetE then
      -- `infer_let` triple at `.full` grade; zeta-substitution at `.io` grade (sound via `renCanon`!)
      let val := w.arena.extra0At a1
      let body := w.arena.extra1At a1
      if isIO then
        let (wSub, bodySub) := w.withWmInst1 1024 body val
        if isSentinel32 bodySub then (wSub, fallbackSentinel32)
        else inferKhm fuel' true wSub bodySub
      else
        let (w1, st) := inferKhm fuel' false w a0
        if isSentinel32 st then (w1, fallbackSentinel32)
        else
          let (w2, uLvl) := ensureSortKhm fuel' w1 st
          if isSentinel32 uLvl then (w2, fallbackSentinel32)
          else
            let (w3, tv) := inferKhm fuel' false w2 val
            if isSentinel32 tv then (w3, fallbackSentinel32)
            else
              let (w4, okVal) := defEqKhm fuel' w3 tv a0
              if okVal != acceptVerdict32 then (w4, fallbackSentinel32)
              else
                let (wSub, bodySub) := w4.withWmInst1 1024 body val
                if isSentinel32 bodySub then (wSub, fallbackSentinel32)
                else inferKhm fuel' false wSub bodySub
    else if t == etagApp then
      -- Lazy `(ExprId, EnvOff)` application-spine typing (`bee-lean` insight!)
      let argBase := w.wm.argSp
      let (w0u, head, okUnw) := w.withUnwindApp 1024 e
      if !okUnw then ({ w0u with wm := w0u.wm.setArgSp argBase }, fallbackSentinel32)
      else
        let argCount := w0u.wm.argSp - argBase
        let (w1, headTy) := inferKhm fuel' isIO w0u head
        if isSentinel32 headTy then
          ({ w1 with wm := w1.wm.setArgSp argBase }, fallbackSentinel32)
        else
          let envBase := w1.wm.envSp
          inferSpineWalkKhm fuel' isIO w1 headTy argBase argCount (0 : UInt32) envBase (0 : UInt32)
    else if t == etagProj then
      -- `Infer.proj`: checks `ProjTableSoA`, `FireSem`, instantiates `entry.body[fieldIdx]`!
      let structCid := a0
      let fieldIdx := w.arena.extra0At a1
      let sub := w.arena.extra1At a1
      let cs := w.arena.env.consts
      if !cs.isVisibleAt structCid w.taskLimit then (w, fallbackSentinel32)
      else
        let tblIdx := cs.aux1At structCid
        if tblIdx == (0 : UInt32) || !Nat.blt tblIdx.toNat w.arena.env.projTbls.structCid.size then
          (w, fallbackSentinel32)
        else
          let pt := w.arena.env.projTbls
          let ti := tblIdx.toNat
          let numFields := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
          if !u32Lt fieldIdx numFields then (w, fallbackSentinel32)
          else
            let w0 := w.noteReadLim (cs.declLimitAt structCid + (1 : UInt32))
            let (w1, tSub) := inferKhm fuel' isIO w0 sub
            if isSentinel32 tSub then (w1, fallbackSentinel32)
            else
              let (w2, te) := whnfKhm fuel' true w1 tSub
              if isSentinel32 te then (w2, fallbackSentinel32)
              else inferProjFinish w2 structCid fieldIdx sub te ti 1024 64 512 1024
    else
      -- `etagBVar` or invalid tag
      (w, fallbackSentinel32)
termination_by structural fuel

/-- Check whether `e` is a proof via `Infer .io e T ∧ Infer .io T (Sort 0)` (`DefEq.proofIrrel` arm).
Strictly runs the slow `Infer .io` path (never mixes `proofFast` with `proofIrrel`, matching `Core.lean:518-529`). -/
def isProofSlowKhm (fuel : Nat) (w : ConIxWorker) (e : ExprId) : ConIxWorker × Bool :=
  match fuel with
  | 0 => (w, false)
  | fuel' + 1 =>
    let (w1, te) := inferKhm fuel' true w e
    if isSentinel32 te then (w1, false)
    else
      let (w2, tte) := inferKhm fuel' true w1 te
      if isSentinel32 tte then (w2, false)
      else
        let (w3, uLvl) := ensureSortKhm fuel' w2 tte
        if isSentinel32 uLvl then (w3, false)
        else (w3, w3.arena.lvlIsAlwaysZero uLvl)
termination_by structural fuel

/-- Compare two spines of the SAME constant `cid` using `(npMaskLo, npMaskHi)` (`§2.2` Multiplier (i)),
walking RIGHT-TO-LEFT (`idx = arity - 1 - j` for `j = 0..arity-1`) so differing value arguments
fail fast before comparing large typeclass instance arguments:
* `1`-bit slots: compare with `defEqKhm`.
* `0`-bit proof slots: skip immediately if `isProofFastExpr a_idx && isProofFastExpr b_idx`
  (`DefEq.proofFast`), else discharge via `isProofSlowKhm` (`DefEq.proofIrrel`)! -/
def defEqConstSpineMaskedLoop (fuel : Nat) (w : ConIxWorker)
    (top1 top2 npLo npHi : UInt32) (arity j : Nat) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    if Nat.ble arity j then (w, acceptVerdict32)
    else
      let idx := arity - 1 - j
      let aj := w.wm.argAt (top1 - UInt32.ofNat idx)
      let bj := w.wm.argAt (top2 - UInt32.ofNat idx)
      if npMaskShouldCompare npLo npHi idx then
        let (w1, ok) := defEqKhm fuel' w aj bj
        if ok != acceptVerdict32 then (w1, fallbackVerdict32)
        else defEqConstSpineMaskedLoop fuel' w1 top1 top2 npLo npHi arity (j + 1)
      else
        -- Proof slot (`0`-bit of `npMask`): skip evaluation & structural comparison!
        let (wF1, pf1) := checkProofFastVisible w aj
        let (wF2, pf2) := if pf1 then checkProofFastVisible wF1 bj else (wF1, false)
        if pf2 then
          defEqConstSpineMaskedLoop fuel' wF2 top1 top2 npLo npHi arity (j + 1)
        else
          let (w1, p1) := isProofSlowKhm fuel' wF2 aj
          if !p1 then (w1, fallbackVerdict32)
          else
            let (w2, p2) := isProofSlowKhm fuel' w1 bj
            if !p2 then (w2, fallbackVerdict32)
            else defEqConstSpineMaskedLoop fuel' w2 top1 top2 npLo npHi arity (j + 1)
termination_by structural fuel

/-- Attempt same-head masked spine comparison for two applications `a, b` of the same constant. -/
def trySameConstSpineKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    let base1 := w.wm.argSp
    let (w0a, h1, ok1) := w.withUnwindApp 1024 a
    if !ok1 || !isConstTag (w0a.arena.exprTag h1) then
      ({ w0a with wm := w0a.wm.setArgSp base1 }, fallbackVerdict32)
    else
      let ar1 := w0a.wm.argSp - base1
      let base2 := w0a.wm.argSp
      let (w0b, h2, ok2) := w0a.withUnwindApp 1024 b
      if !ok2 || !isConstTag (w0b.arena.exprTag h2) then
        ({ w0b with wm := w0b.wm.setArgSp base1 }, fallbackVerdict32)
      else
        let ar2 := w0b.wm.argSp - base2
        let cid1 := w0b.arena.exprArg0 h1
        let cid2 := w0b.arena.exprArg0 h2
        if cid1 != cid2 || ar1 != ar2 then
          ({ w0b with wm := w0b.wm.setArgSp base1 }, (2 : UInt32))
        else
          let ⟨w1, lvlsOk⟩ := w0b.runConstLvlsIsEquivSelf h1 h2
          if !lvlsOk then
            ({ w1 with wm := w1.wm.setArgSp base1 }, (2 : UInt32))
          else
            let cs := w1.arena.env.consts
            let (npLo, npHi) := computeCallSiteNonProofMask w1.arena h1
            let w2 := if cs.isVisibleAt cid1 w1.taskLimit then
                        w1.noteReadLim (cs.declLimitAt cid1 + (1 : UInt32))
                      else w1
            let top1 := base1 + ar1 - (1 : UInt32)
            let top2 := base2 + ar2 - (1 : UInt32)
            let (w3, okSpine) :=
              defEqConstSpineMaskedLoop fuel' w2 top1 top2 npLo npHi ar1.toNat 0
            let resCode := if okSpine == acceptVerdict32 then acceptVerdict32 else (2 : UInt32)
            ({ w3 with wm := w3.wm.setArgSp base1 }, resCode)
termination_by structural fuel

/-- Lazy delta unfolding loop (`DefEq.redL` + `Red.delta`), comparing `headHint` eagerness
and checking `defeqC` / `defeqFailC` between delta steps (matching `Native.lean:1330`). -/
def defEqLazyDeltaKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × ExprId × ExprId × Bool :=
  match fuel with
  | 0 => (w, a, b, false)
  | fuel' + 1 =>
    if a == b then (w, a, b, true)
    else if w.arena.isScratchFull then (w, a, b, false)
    else
      let key := packDefEqKey a b
      let hit := w.defeqC.getHit key w.curEpoch w.taskLimit w.taskCaps
      if hit.isHit && hit.val == acceptVerdict32 then
        (w.noteReadLim hit.reqLim, a, b, true)
      else if w.defeqFailC.getSessionRaw key w.taskEpoch != notFound32 then
        (w, a, b, false)
      else
        let cmp := cmpHeadHint w a b
        if cmp == (1 : UInt32) then
          -- Mirror `Native.lean:1343`: if `b` is proj-headed, try full-delta `whnf` on `b` before unfolding `a`!
          let (wP, bP, projProg) :=
            if hasProjHead w.arena b then
              let (wB, b1) := whnfKhm fuel' true w b
              if !isSentinel32 b1 && !projHeadUnchanged wB.arena b b1 then (wB, b1, true)
              else (wB, b, false)
            else (w, b, false)
          if projProg then
            let (wR, okR) := defEqKhm fuel' wP a bP
            (wR, a, bP, beqU32 okR acceptVerdict32)
          else
            let (w1, a') := unfoldHeadOnce wP a
            if a' == notFound32 || isSentinel32 a' then (w1, a, b, false)
            else
              let (w2, aW) := whnfKhm fuel' false w1 a'
              if isSentinel32 aW then (w2, a, b, false)
              else
                let (wR, okR) := defEqKhm fuel' w2 aW b
                (wR, aW, b, beqU32 okR acceptVerdict32)
        else if cmp == (2 : UInt32) then
          -- Mirror `Native.lean:1357`: if `a` is proj-headed, try full-delta `whnf` on `a` before unfolding `b`!
          let (wP, aP, projProg) :=
            if hasProjHead w.arena a then
              let (wA, a1) := whnfKhm fuel' true w a
              if !isSentinel32 a1 && !projHeadUnchanged wA.arena a a1 then (wA, a1, true)
              else (wA, a, false)
            else (w, a, false)
          if projProg then
            let (wR, okR) := defEqKhm fuel' wP aP b
            (wR, aP, b, beqU32 okR acceptVerdict32)
          else
            let (w1, b') := unfoldHeadOnce wP b
            if b' == notFound32 || isSentinel32 b' then (w1, a, b, false)
            else
              let (w2, bW) := whnfKhm fuel' false w1 b'
              if isSentinel32 bW then (w2, a, b, false)
              else
                let (wR, okR) := defEqKhm fuel' w2 a bW
                (wR, a, bW, beqU32 okR acceptVerdict32)
        else
          -- Equal eagerness: check if both are unfoldable at same height!
          if isUnfoldableExpr w a && isUnfoldableExpr w b then
            -- Try same-head masked short-circuit ONLY on `hintRegular` (never `hintAbbrev`, matching `Native.lean`!)
            let (h1, _) := getAppHeadLoop w.arena 256 a 0
            let (h2, _) := getAppHeadLoop w.arena 256 b 0
            let hk1 := cmetaHintKind (w.arena.env.consts.meta0At (w.arena.exprArg0 h1))
            let sameHead :=
              isConstTag (w.arena.exprTag h1) && isConstTag (w.arena.exprTag h2) &&
              w.arena.exprArg0 h1 == w.arena.exprArg0 h2 &&
              hk1 == hintRegular
            if sameHead then
              let (wTry, okSame) := trySameConstSpineKhm fuel' w a b
              if okSame == acceptVerdict32 then (wTry, a, b, true)
              else
                let (w1, a') := unfoldHeadOnce wTry a
                let (w2, b') := unfoldHeadOnce w1 b
                if a' == notFound32 || b' == notFound32 || isSentinel32 a' || isSentinel32 b' then
                  (w2, a, b, false)
                else
                  let (w3, aW) := whnfKhm fuel' false w2 a'
                  let (w4, bW) := if isSentinel32 aW then (w3, fallbackSentinel32) else whnfKhm fuel' false w3 b'
                  if isSentinel32 bW then (w4, a, b, false)
                  else
                    let (wR, okR) := defEqKhm fuel' w4 aW bW
                    (wR, aW, bW, beqU32 okR acceptVerdict32)
            else
              let (w1, a') := unfoldHeadOnce w a
              let (w2, b') := unfoldHeadOnce w1 b
              if a' == notFound32 || b' == notFound32 || isSentinel32 a' || isSentinel32 b' then
                (w2, a, b, false)
              else
                let (w3, aW) := whnfKhm fuel' false w2 a'
                let (w4, bW) := if isSentinel32 aW then (w3, fallbackSentinel32) else whnfKhm fuel' false w3 b'
                if isSentinel32 bW then (w4, a, b, false)
                else
                  let (wR, okR) := defEqKhm fuel' w4 aW bW
                  (wR, aW, bW, beqU32 okR acceptVerdict32)
          else
            (w, a, b, false)
termination_by structural fuel

/-- Function η check (`DefEq.eta`): `lamId` vs non-lambda `other`. -/
def tryFunEtaKhm (fuel : Nat) (w : ConIxWorker) (lamId other : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    let ty1 := w.arena.exprArg0 lamId
    let body1 := w.arena.exprArg1 lamId
    let pw1 := w.arena.exprPwCode lamId
    let (w1, tb) := inferKhm fuel' true w other
    if isSentinel32 tb then (w1, fallbackVerdict32)
    else
      let (w2, wtb) := whnfKhm fuel' true w1 tb
      if isSentinel32 wtb || w2.arena.exprTag wtb != etagForallE then (w2, fallbackVerdict32)
      else
        let ty2 := w2.arena.exprArg0 wtb
        let pw2 := w2.arena.exprPwCode wtb
        if !pwCodeValid pw1 || pw1 != pw2 then (w2, fallbackVerdict32)
        else
          let (w3, okDom) := defEqKhm fuel' w2 ty2 ty1
          if okDom != acceptVerdict32 then (w3, fallbackVerdict32)
          else
            let (w3o, b1Open, appOther) := w3.withOpenBinderEta 1024 ty1 body1 other
            if isSentinel32 appOther then (w3o, fallbackVerdict32)
            else
              let (w4, okBody) := defEqKhm fuel' w3o b1Open appOther
              ({ w4 with fvars := w4.fvars.closeBinder }, okBody)
termination_by structural fuel

/-- **Accept-Only Definitional Equality (`defEqKhm`):**
Returns `1` (`acceptVerdict32`) ONLY when provable in `IxCK.Kernel.Rules.DefEq`
(zero unrestricted transitivity; zero negative cross-decl cache verdicts!),
or `0` (`fallbackVerdict32`) on non-equality / fallback. -/
def defEqKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    if !isValidHandle32 a || !isValidHandle32 b || w.arena.isScratchFull then (w, fallbackVerdict32)
    else if a == b then (w, acceptVerdict32)
    else
      let (wF1, pf1) := checkProofFastVisible w a
      let (wF2, pf2) := if pf1 then checkProofFastVisible wF1 b else (wF1, false)
      if pf2 then
        -- `DefEq.proofFast`: O(1) bit check + prefix visibility & `maxReadLim`
        (wF2, acceptVerdict32)
      else
        let key := packDefEqKey a b
        let hit := wF2.defeqC.getHit key wF2.curEpoch wF2.taskLimit wF2.taskCaps
        if hit.isHit && hit.val == acceptVerdict32 then
          (wF2.noteReadLim hit.reqLim, acceptVerdict32)
        else if wF2.defeqFailC.getSessionRaw key wF2.taskEpoch != notFound32 then
          (wF2, fallbackVerdict32)
        else
          let savedLim := wF2.maxReadLim
          let w0 := { wF2 with maxReadLim := (0 : UInt32) }
          let (w1, verdict) := defEqCoreKhm fuel' w0 a b
          if verdict == acceptVerdict32 then
            let subReq := w1.maxReadLim
            (w1.insertDefEqC key acceptVerdict32 subReq savedLim, acceptVerdict32)
          else
            let doIns := Nat.ble 64 fuel' && !w1.arena.isScratchFull
            (w1.insertDefEqFailC key savedLim doIns, fallbackVerdict32)
termination_by structural fuel

/-- Uncached body of `defEqKhm` matching `IxCK.Kernel.Rules.DefEq`. -/
def defEqCoreKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    let ta := w.arena.exprTag a
    let tb := w.arena.exprTag b
    -- Quick same-tag structural checks before WHNF (`quickDefEq`)
    if ta == etagSort && tb == etagSort then
      let ⟨w1, ok⟩ := w.runLvlIsEquiv (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
      (w1, if ok then acceptVerdict32 else fallbackVerdict32)
    else if ta == etagFVar && tb == etagFVar && w.arena.exprArg0 a == w.arena.exprArg0 b then
      (w, acceptVerdict32)
    else if isNatTag ta && isNatTag tb then
      (w, if Nat.beq (w.arena.exprNatVal a) (w.arena.exprNatVal b) then acceptVerdict32 else fallbackVerdict32)
    else if ta == etagStrLit && tb == etagStrLit then
      (w, if w.arena.strLitEq a b then acceptVerdict32 else fallbackVerdict32)
    else if (ta == etagForallE && tb == etagForallE) || (ta == etagLam && tb == etagLam) then
      if !pwCodeValid (w.arena.exprPwCode a) || w.arena.exprPwCode a != w.arena.exprPwCode b then
        (w, fallbackVerdict32)
      else
        let dom1 := w.arena.exprArg0 a
        let dom2 := w.arena.exprArg0 b
        let (w1, okDom) := defEqKhm fuel' w dom1 dom2
        if okDom != acceptVerdict32 then (w1, fallbackVerdict32)
        else
          -- Open BOTH bodies with the RIGHT domain `dom2` (`DefEq.forallE` / `DefEq.lam`)!
          let bodyA := w1.arena.exprArg1 a
          let bodyB := w1.arena.exprArg1 b
          let (w1o, b1, b2) := w1.withOpenBinderInst2 1024 dom2 bodyA bodyB
          if isSentinel32 b2 then (w1o, fallbackVerdict32)
          else
            let (w2, okBody) := defEqKhm fuel' w1o b1 b2
            ({ w2 with fvars := w2.fvars.closeBinder }, okBody)
    else
      -- Reduce both sides via Krivine Head Machine (`whnfKhm false`, `DefEq.redL` + `DefEq.symm`)
      let (w1, a1) := whnfKhm fuel' false w a
      if isSentinel32 a1 then (w1, fallbackVerdict32)
      else
        let (w2, b1) := whnfKhm fuel' false w1 b
        if isSentinel32 b1 then (w2, fallbackVerdict32)
        else if a1 == b1 then (w2, acceptVerdict32)
        else
          let (w2a, pf1a) := checkProofFastVisible w2 a1
          let (w2b, pf1b) := if pf1a then checkProofFastVisible w2a b1 else (w2a, false)
          if pf1b then (w2b, acceptVerdict32)
          else
            -- `DefEq.natOffset` before lazy delta (avoids unfolding `Nat.add` into `Nat.rec`!)
            let (wN1, baExpr, bbExpr, offReady) := defEqNatOffsetPrep w2b a1 b1
            let (w2c, offHit) :=
              if offReady then
                let (wN2, okBase) := defEqKhm fuel' wN1 baExpr bbExpr
                (wN2, beqU32 okBase acceptVerdict32)
              else (wN1, false)
            if offHit then (w2c, acceptVerdict32)
            else if capsHasStr w2c.taskCaps &&
                ((w2c.arena.exprTag a1 == etagStrLit && strLitMatchesOfList w2c.arena a1 b1) ||
                 (w2c.arena.exprTag b1 == etagStrLit && strLitMatchesOfList w2c.arena b1 a1)) then
              (w2c, acceptVerdict32)
            else
            -- Lazy delta loop (`Red.delta` + same-head masked short-circuit) — skip when neither side unfolds!
            if isUnfoldableExpr w2c a1 || isUnfoldableExpr w2c b1 then
              -- Check `DefEq.proofIrrel` BEFORE lazy delta on potential proofs (kills proof-unfolding spin-loops!)
              let (w2p, prfHit) :=
                if isNeverProofFast w2c.arena a1 || isNeverProofFast w2c.arena b1 then (w2c, false)
                else
                  let (wP1, p1) := isProofSlowKhm fuel' w2c a1
                  if !p1 then (wP1, false)
                  else isProofSlowKhm fuel' wP1 b1
              if prfHit then (w2p, acceptVerdict32)
              else
              let (w3, a2, b2, matched) := defEqLazyDeltaKhm fuel' w2p a1 b1
              if matched || a2 == b2 then (w3, acceptVerdict32)
              else if w3.defeqFailC.getSessionRaw (packDefEqKey a2 b2) w3.taskEpoch != notFound32 then
                (w3, fallbackVerdict32)
              else
                let (w3a, pf2a) := checkProofFastVisible w3 a2
                let (w3b, pf2b) := if pf2a then checkProofFastVisible w3a b2 else (w3a, false)
                if pf2b then (w3b, acceptVerdict32)
                else defEqStuckKhm fuel' w3b a2 b2
            else
              defEqStuckKhm fuel' w2c a1 b1
termination_by structural fuel

/-- Post-delta structural, `Nat`, `η`, `proofIrrel`, and `unitLike` arms of `DefEq`. -/
def defEqStuckKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    let ta := w.arena.exprTag a
    let tb := w.arena.exprTag b
    if ta == etagSort && tb == etagSort then
      let ⟨w1, ok⟩ := w.runLvlIsEquiv (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
      (w1, if ok then acceptVerdict32 else fallbackVerdict32)
    else if ta == etagFVar && tb == etagFVar && w.arena.exprArg0 a == w.arena.exprArg0 b then
      (w, acceptVerdict32)
    else if isConstTag ta && isConstTag tb then
      if w.arena.exprArg0 a != w.arena.exprArg0 b then (w, fallbackVerdict32)
      else
        let ⟨w1, ok⟩ := w.runConstLvlsIsEquivSelf a b
        (w1, if ok then acceptVerdict32 else fallbackVerdict32)
    else if (ta == etagForallE && tb == etagForallE) || (ta == etagLam && tb == etagLam) then
      defEqCoreKhm fuel' w a b
    else if isNatTag ta && isNatTag tb then
      (w, if Nat.beq (w.arena.exprNatVal a) (w.arena.exprNatVal b) then acceptVerdict32 else fallbackVerdict32)
    else if ta == etagStrLit && tb == etagStrLit then
      (w, if w.arena.strLitEq a b then acceptVerdict32 else fallbackVerdict32)
    -- `DefEq.natZero` / `DefEq.natSucc` (both directions via `DefEq.symm`)
    else if isNatTag ta && tb == etagConst0 && w.arena.exprArg0 b == cidNatZero then
      (w, if Nat.beq (w.arena.exprNatVal a) 0 then acceptVerdict32 else fallbackVerdict32)
    else if isNatTag tb && ta == etagConst0 && w.arena.exprArg0 a == cidNatZero then
      (w, if Nat.beq (w.arena.exprNatVal b) 0 then acceptVerdict32 else fallbackVerdict32)
    else if isNatTag ta && tb == etagApp &&
        w.arena.exprTag (w.arena.exprArg0 b) == etagConst0 &&
        w.arena.exprArg0 (w.arena.exprArg0 b) == cidNatSucc then
      let n := w.arena.exprNatVal a
      if Nat.beq n 0 then (w, fallbackVerdict32)
      else
        let bArg := w.arena.exprArg1 b
        let (w1, litPrev) := w.withMkNatLit (n - 1)
        if isSentinel32 litPrev then (w1, fallbackVerdict32)
        else defEqKhm fuel' w1 litPrev bArg
    else if isNatTag tb && ta == etagApp &&
        w.arena.exprTag (w.arena.exprArg0 a) == etagConst0 &&
        w.arena.exprArg0 (w.arena.exprArg0 a) == cidNatSucc then
      let n := w.arena.exprNatVal b
      if Nat.beq n 0 then (w, fallbackVerdict32)
      else
        let aArg := w.arena.exprArg1 a
        let (w1, litPrev) := w.withMkNatLit (n - 1)
        if isSentinel32 litPrev then (w1, fallbackVerdict32)
        else defEqKhm fuel' w1 aArg litPrev
    -- Application congruence (masked same-const fast path, applied proj congruence `projPairRes`, then general `DefEq.app`)
    else if ta == etagApp && tb == etagApp then
      let (w1, okConst) := trySameConstSpineKhm fuel' w a b
      if okConst == acceptVerdict32 then (w1, acceptVerdict32)
      else if okConst == (2 : UInt32) then
        -- Same constant head & arity already failed spine/levels: avoid O(2^arity) prefix re-walk!
        tryProofIrrelOrUnitKhm fuel' w1 a b
      else if hasProjHead w1.arena a && hasProjHead w1.arena b then
        -- Applied `.proj` congruence (`projPairRes`, matching `Native.lean:1387`, #1 Mathlib CPU consumer!)
        let base1 := w1.wm.argSp
        let (w1a, h1, ok1) := w1.withUnwindApp 1024 a
        let ar1 := w1a.wm.argSp - base1
        let base2 := w1a.wm.argSp
        let (w1b, h2, ok2) := if ok1 then w1a.withUnwindApp 1024 b else (w1a, b, false)
        let ar2 := w1b.wm.argSp - base2
        if ok1 && ok2 && ar1 == ar2 &&
            w1b.arena.exprTag h1 == etagProj && w1b.arena.exprTag h2 == etagProj &&
            w1b.arena.exprArg0 h1 == w1b.arena.exprArg0 h2 &&
            w1b.arena.extra0At (w1b.arena.exprArg1 h1) == w1b.arena.extra0At (w1b.arena.exprArg1 h2) then
          let (w2, okSub) := defEqKhm fuel' w1b
            (w1b.arena.extra1At (w1b.arena.exprArg1 h1))
            (w1b.arena.extra1At (w1b.arena.exprArg1 h2))
          if okSub == acceptVerdict32 then
            let top1 := base1 + ar1 - (1 : UInt32)
            let top2 := base2 + ar2 - (1 : UInt32)
            let (w3, okArgs) := checkArgSlicesDefEq fuel' w2 top1 top2 ar1.toNat 0
            let w3R := setWorkerArgSp w3 w3.wm base1
            if okArgs == acceptVerdict32 then (w3R, acceptVerdict32)
            else tryProofIrrelOrUnitKhm fuel' w3R a b
          else
            tryProofIrrelOrUnitKhm fuel' (setWorkerArgSp w2 w2.wm base1) a b
        else
          tryProofIrrelOrUnitKhm fuel' (setWorkerArgSp w1b w1b.wm base1) a b
      else
        let (w2, okFn) := defEqKhm fuel' w1 (w1.arena.exprArg0 a) (w1.arena.exprArg0 b)
        if okFn == acceptVerdict32 then
          let (w3, okArg) := defEqKhm fuel' w2 (w2.arena.exprArg1 a) (w2.arena.exprArg1 b)
          if okArg == acceptVerdict32 then (w3, acceptVerdict32)
          else tryProofIrrelOrUnitKhm fuel' w3 a b
        else
          tryProofIrrelOrUnitKhm fuel' w2 a b
    -- Projection congruence (`DefEq.proj`)
    else if ta == etagProj && tb == etagProj &&
        w.arena.exprArg0 a == w.arena.exprArg0 b &&
        w.arena.extra0At (w.arena.exprArg1 a) == w.arena.extra0At (w.arena.exprArg1 b) then
      let (w1, okSub) := defEqKhm fuel' w
        (w.arena.extra1At (w.arena.exprArg1 a))
        (w.arena.extra1At (w.arena.exprArg1 b))
      if okSub == acceptVerdict32 then (w1, acceptVerdict32)
      else tryProofIrrelOrUnitKhm fuel' w1 a b
    -- Function `η` (`DefEq.eta`, both orientations)
    else if ta == etagLam then
      let (w1, okEta) := tryFunEtaKhm fuel' w a b
      if okEta == acceptVerdict32 then (w1, acceptVerdict32)
      else tryProofIrrelOrUnitKhm fuel' w1 a b
    else if tb == etagLam then
      let (w1, okEta) := tryFunEtaKhm fuel' w b a
      if okEta == acceptVerdict32 then (w1, acceptVerdict32)
      else tryProofIrrelOrUnitKhm fuel' w1 a b
    else
      tryProofIrrelOrUnitKhm fuel' w a b
termination_by structural fuel

/-- Full-delta projection retry (for `cheapProj` mode) followed by slow `DefEq.proofIrrel`,
`DefEq.structEta`, basis `DefEq.unitLike` (`PUnit`), and general `DefEq.structUnit` discharge. -/
def tryProofIrrelOrUnitKhm (fuel : Nat) (w : ConIxWorker) (a b : ExprId) : ConIxWorker × UInt32 :=
  match fuel with
  | 0 => (w, fallbackVerdict32)
  | fuel' + 1 =>
    -- If either side is headed by a stuck `etagProj` under cheap `whnfCore`, try full-delta `whnf`!
    let hpA := hasProjHead w.arena a
    let hpB := hasProjHead w.arena b
    let (wP, aP, bP, projOk) :=
      if hpA || hpB then
        let (wA, a1) := if hpA then whnfKhm fuel' true w a else (w, a)
        if isSentinel32 a1 then (wA, a, b, false)
        else
          let (wB, b1) := if hpB then whnfKhm fuel' true wA b else (wA, b)
          if isSentinel32 b1 then (wB, a1, b, false)
          else
            let progA := hpA && !projHeadUnchanged wB.arena a a1
            let progB := hpB && !projHeadUnchanged wB.arena b b1
            (wB, if progA then a1 else a, if progB then b1 else b, progA || progB)
      else (w, a, b, false)
    if projOk then
      defEqKhm fuel' wP aP bP
    else
    let (w1, pA) :=
      if isNeverProofFast wP.arena a || isNeverProofFast wP.arena b then (wP, false)
      else isProofSlowKhm fuel' wP a
    if pA then
      let (w2, pB) := isProofSlowKhm fuel' w1 b
      if pB then (w2, acceptVerdict32) else (w2, fallbackVerdict32)
    else
      -- Structure `η` (`DefEq.structEta`, Rank #1 fallback across Init/InitStd/Mathlib!)
      let etaDir := pickStructEtaDir w1 a b
      if etaDir != (0 : UInt32) then
        let x := if etaDir == (1 : UInt32) then a else b
        let y := if etaDir == (1 : UInt32) then b else a
        let (wE1, tb) := inferKhm fuel' true w1 y
        if isSentinel32 tb then (wE1, fallbackVerdict32)
        else
          let (wE2, wtb) := whnfKhm fuel' true wE1 tb
          if isSentinel32 wtb then (wE2, fallbackVerdict32)
          else
            let aBase := wE2.wm.argSp
            let (wE2a, hX, okX) := wE2.withUnwindApp 1024 x
            let arX := wE2a.wm.argSp - aBase
            let tBase := wE2a.wm.argSp
            let (wE3, hT, okT) :=
              if okX then wE2a.withUnwindApp 1024 wtb else (wE2a, wtb, false)
            let arT := wE3.wm.argSp - tBase
            if !okX || !okT || !isConstTag (wE3.arena.exprTag hX) || !isConstTag (wE3.arena.exprTag hT) then
              (setWorkerArgSp wE3 wE3.wm aBase, fallbackVerdict32)
            else
              let ctorCid := wE3.arena.exprArg0 hX
              let structCid := wE3.arena.exprArg0 hT
              if !structEtaMetaOk wE3.arena wE3.taskLimit ctorCid structCid hX hT arX arT then
                (setWorkerArgSp wE3 wE3.wm aBase, fallbackVerdict32)
              else
                let cs := wE3.arena.env.consts
                let pt := wE3.arena.env.projTbls
                let ti := (cs.aux1At structCid).toNat
                let cnP := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
                let cnF := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
                let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
                let rawIndTy := cs.typeIdAt structCid
                let ⟨wE4, lvlsOk⟩ := wE3.runConstLvlsIsEquivSelf hX hT
                if !lvlsOk then
                  (setWorkerArgSp wE4 wE4.wm aBase, fallbackVerdict32)
                else
                  let (wE5, indTy) :=
                    if Nat.beq nLvls 0 || !wE4.arena.exprHasLP rawIndTy then (wE4, rawIndTy)
                    else
                      let ⟨wI, tyI⟩ := wE4.runWmInstLevelsCached hT rawIndTy nLvls 1024
                      (wI, tyI)
                  if isSentinel32 indTy then
                    (setWorkerArgSp wE5 wE5.wm aBase, fallbackVerdict32)
                  else
                    let (wE6, resCert) :=
                      checkTelescopeCertsKhm fuel' wE5 indTy tBase cnP (0 : UInt32) nullHandle false
                    if isSentinel32 resCert then
                      (setWorkerArgSp wE6 wE6.wm aBase, fallbackVerdict32)
                    else
                      let (wE7, okParams) :=
                        checkArgSlicesDefEq fuel' wE6
                          (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0
                      if okParams != acceptVerdict32 then
                        (setWorkerArgSp wE7 wE7.wm aBase, fallbackVerdict32)
                      else
                        let pBase := wE7.wm.argSp
                        let (wE7p, okPush) := wE7.withPushEtaProjs structCid y cnF.toNat
                        if !okPush then
                          (setWorkerArgSp wE7p wE7p.wm aBase, fallbackVerdict32)
                        else
                          let (wE8, okFields) :=
                            checkArgSlicesDefEq fuel' wE7p
                              (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0
                          let wE8R := setWorkerArgSp wE8 wE8.wm aBase
                          if okFields != acceptVerdict32 then (wE8R, fallbackVerdict32)
                          else
                            let wE9 := (wE8R.noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))).noteReadLim
                              (cs.declLimitAt structCid + (1 : UInt32))
                            (wE9, acceptVerdict32)
      else
        -- Basis `DefEq.unitLike` (`PUnit`) & general `DefEq.structUnit` (`indCapUnitLike`)
        let ta0 := w1.arena.exprTag a
        let tb0 := w1.arena.exprTag b
        if ta0 == etagSort || tb0 == etagSort || ta0 == etagForallE || tb0 == etagForallE ||
            ta0 == etagLam || tb0 == etagLam || isNatTag ta0 || isNatTag tb0 ||
            ta0 == etagStrLit || tb0 == etagStrLit then
          (w1, fallbackVerdict32)
        else
          let (w2, ta) := inferKhm fuel' true w1 a
          if isSentinel32 ta then (w2, fallbackVerdict32)
          else
            let (w3, wta) := whnfKhm fuel' true w2 ta
            if isSentinel32 wta then (w3, fallbackVerdict32)
            else if capsHasPUnit w3.taskCaps && w3.arena.env.consts.isVisibleAt cidPUnit w3.taskLimit &&
                isConstTag (w3.arena.exprTag wta) && w3.arena.exprArg0 wta == cidPUnit then
              let (w4, tb) := inferKhm fuel' true w3 b
              if isSentinel32 tb then (w4, fallbackVerdict32)
              else
                let (w5, wtb) := whnfKhm fuel' true w4 tb
                if isSentinel32 wtb || !isConstTag (w5.arena.exprTag wtb) || w5.arena.exprArg0 wtb != cidPUnit then
                  (w5, fallbackVerdict32)
                else
                  let w6 := w5.noteReadLim (w5.arena.env.consts.declLimitAt cidPUnit + (1 : UInt32))
                  (w6, acceptVerdict32)
            else
              let tBase := w3.wm.argSp
              let (w3a, hT, okT) := w3.withUnwindApp 1024 wta
              let arT := w3a.wm.argSp - tBase
              if !okT || !isConstTag (w3a.arena.exprTag hT) then
                (setWorkerArgSp w3a w3a.wm tBase, fallbackVerdict32)
              else
                let structCid := w3a.arena.exprArg0 hT
                if !structUnitMetaOk w3a.arena w3a.taskLimit structCid hT then
                  (setWorkerArgSp w3a w3a.wm tBase, fallbackVerdict32)
                else
                  let cs := w3a.arena.env.consts
                  let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
                  let rawIndTy := cs.typeIdAt structCid
                  let (w4, indTy) :=
                    if Nat.beq nLvls 0 || !w3a.arena.exprHasLP rawIndTy then (w3a, rawIndTy)
                    else
                      let ⟨wI, tyI⟩ := w3a.runWmInstLevelsCached hT rawIndTy nLvls 1024
                      (wI, tyI)
                  if isSentinel32 indTy then
                    (setWorkerArgSp w4 w4.wm tBase, fallbackVerdict32)
                  else
                    let (w5, resCert) :=
                      checkTelescopeCertsKhm fuel' w4 indTy tBase arT (0 : UInt32) nullHandle false
                    let w5R := setWorkerArgSp w5 w5.wm tBase
                    if isSentinel32 resCert || w5R.arena.exprTag resCert != etagSort then
                      (w5R, fallbackVerdict32)
                    else
                      let (w6, tb) := inferKhm fuel' true w5R b
                      if isSentinel32 tb then (w6, fallbackVerdict32)
                      else
                        let (w7, wtb) := whnfKhm fuel' true w6 tb
                        if isSentinel32 wtb then (w7, fallbackVerdict32)
                        else
                          let (w8, okEq) := defEqKhm fuel' w7 wta wtb
                          if okEq != acceptVerdict32 then (w8, fallbackVerdict32)
                          else
                            let w9 := w8.noteReadLim (cs.declLimitAt structCid + (1 : UInt32))
                            (w9, acceptVerdict32)
termination_by structural fuel

end

/-- Convenience wrapper for head-reduction without δ-unfolding (`whnfCore`). -/
@[inline] def whnfCoreKhm (fuel : Nat) (w : ConIxWorker) (e : ExprId) : ConIxWorker × ExprId :=
  whnfKhm fuel false w e

/-! ## Top-Level Accept-Only Declaration Checkers (`1` = `ACCEPT`, `0` = `FALLBACK`) -/

/-- Check that closed type expression `tyId` inhabits some `Sort u` at `(declLimit, capsSnap)`.
Returns `1` (`acceptVerdict32`) on verified accept, `0` (`fallbackVerdict32`) otherwise. -/
def checkTypeFast (w : ConIxWorker) (declLimit capsSnap : UInt32) (tyId : ExprId)
    (fuel : Nat := 1024) : ConIxWorker × UInt32 :=
  let w0 := w.beginTask declLimit capsSnap
  if !isValidHandle32 tyId || !w0.arena.isClosedExact tyId || w0.arena.exprHasFVar tyId then
    (w0, fallbackVerdict32)
  else
    let (w1, st) := inferKhm fuel false w0 tyId
    if isSentinel32 st then (w1, fallbackVerdict32)
    else
      let (w2, uLvl) := ensureSortKhm fuel w1 st
      if isSentinel32 uLvl then (w2, fallbackVerdict32)
      else (w2, acceptVerdict32)

/-- Accept-only declaration checker for a closed `(tyId, valId)` theorem or definition task:
1. Checks `tyId` and `valId` are valid closed handles (`bvarBound == 0 ∧ !hasFVar`).
2. Infers `tyId : Sort u` (requiring `lvlIsAlwaysZero u` when `isThm = true`!).
3. Infers `valId : tv` at `.full` grade.
4. Verifies `defEqKhm tv tyId == 1`.
Returns `1` (`acceptVerdict32`) ONLY on full proof-sound accept, else `0` (`fallbackVerdict32`). -/
def checkValTaskFast (w : ConIxWorker) (declLimit capsSnap : UInt32)
    (isThm : Bool) (tyId valId : ExprId) (fuel : Nat := 1024) : ConIxWorker × UInt32 :=
  let w0 := w.beginTask declLimit capsSnap
  if !isValidHandle32 tyId || !isValidHandle32 valId ||
      !w0.arena.isClosedExact tyId || w0.arena.exprHasFVar tyId ||
      !w0.arena.isClosedExact valId || w0.arena.exprHasFVar valId then
    (w0, fallbackVerdict32)
  else
    let (w1, st) := inferKhm fuel false w0 tyId
    if isSentinel32 st then (w1, fallbackVerdict32)
    else
      let (w2, uLvl) := ensureSortKhm fuel w1 st
      if isSentinel32 uLvl then (w2, fallbackVerdict32)
      else if isThm && !w2.arena.lvlIsAlwaysZero uLvl then
        (w2, fallbackVerdict32)
      else
        let (w3, tv) := inferKhm fuel false w2 valId
        if isSentinel32 tv then (w3, fallbackVerdict32)
        else defEqKhm fuel w3 tv tyId

/-! ## Specification Hook for Track 3 (`IxCK.ConIx.Verify.FastSound`) -/

/-- Accept-only soundness contract for Track 3 (`conIxFast_accept_sound`):
whenever `checkValTaskFast` returns `1` (`acceptVerdict32`), the decoded `toExpr`
terms satisfy `IxCK.Kernel.Rules.{Infer, DefEq}` at prefix `< declLimit`. -/
def FastAcceptOutcome (verdict : UInt32) : Prop :=
  verdict = acceptVerdict32

/-! ## Pure Total Built-In Self-Test Suite (Zero `String`, Zero `IO`, `IxCC`-Compilable) -/

/-- Build a minimal self-contained test `ConIxEnv` with `Nat`, `Bool`, `False`, `Pair`
structure + projection table, `Bool.rec`, `Nat.rec`, `Nat.add`, `Nat.mul`, `Nat.beq`,
`Nat.ble`, `P : Nat → Prop`, and a `defn` + `thm` + `opaque` for testing all 6 modules! -/
def mkSelfTestEnv : ConIxEnv :=
  let env0 := ConIxEnv.empty 128 256
  let (lvls1, lvl1) := env0.levels.mkSucc (0 : UInt32)
  let env1 := { env0 with levels := lvls1 }
  let (env2, eProp) := env1.mkSort (0 : UInt32)
  let (env3, eType0) := env2.mkSort lvl1
  -- 0: Nat : Type 0 (limit 0)
  let env4 := installConstWithMasks env3 cidNat (.role .nat) ckindInd hintOpaque false 0
    eType0 nullHandle 0 0 0 0 0 lvl1
  let (env5, eNat) := env4.mkConst0 cidNat
  -- 1: Nat.zero : Nat (limit 1)
  let env6 := installConstWithMasks env5 cidNatZero (.role .natZero) ckindCtor hintOpaque false 0
    eNat nullHandle (packHiLo16 0 0) cidNat 1 0 0
  -- 2: Nat.succ : Nat → Nat (limit 2)
  let (env7, eNatToNat) := env6.mkForallE eNat eNat pwCodeNever
  let env8 := installConstWithMasks env7 cidNatSucc (.role .natSucc) ckindCtor hintOpaque false 0
    eNatToNat nullHandle (packHiLo16 0 1) cidNat 2 0 capBitNat
  -- 4: Bool : Type 0 (limit 3)
  let env9 := installConstWithMasks env8 cidBool (.role .bool) ckindInd hintOpaque false 0
    eType0 nullHandle 0 0 3 0 capBitNat lvl1
  let (env10, eBool) := env9.mkConst0 cidBool
  -- 5: Bool.false : Bool (limit 4), 6: Bool.true : Bool (limit 5)
  let env11 := installConstWithMasks env10 cidBoolFalse (.role .boolFalse) ckindCtor hintOpaque false 0
    eBool nullHandle (packHiLo16 0 0) cidBool 4 0 capBitNat
  let env12 := installConstWithMasks env11 cidBoolTrue (.role .boolTrue) ckindCtor hintOpaque false 0
    eBool nullHandle (packHiLo16 0 0) cidBool 5 0 capBitNat
  -- 7: Bool.rec : ∀ (motive : Bool → Type 0) (f t : motive ...), ∀ (b : Bool), ... (limit 6)
  -- Simplified non-dependent Type-0 recursor: ∀ (C : Type 0), C → C → Bool → C (mI=3, rP=3)
  let (env13, bv0) := env12.mkBVar 0
  let (env14, bv1) := env13.mkBVar 1
  let (env15, bv2) := env14.mkBVar 2
  let (env16, br3) := env15.mkForallE eBool bv2 pwCodeNever
  let (env17, br2) := env16.mkForallE bv1 br3 pwCodeNever
  let (env18, br1) := env17.mkForallE bv0 br2 pwCodeNever
  let (env19, eBoolRecTy) := env18.mkForallE eType0 br1 pwCodeNever
  -- rhsFalse = λ C f t, f = lam Type0 (lam bv0 (lam bv1 bv1))
  let (env20, rf2) := env19.mkLam bv1 bv1 pwCodeNever
  let (env21, rf1) := env20.mkLam bv0 rf2 pwCodeNever
  let (env22, rhsFalse) := env21.mkLam eType0 rf1 pwCodeNever
  -- rhsTrue = λ C f t, t = lam Type0 (lam bv0 (lam bv1 bv0))
  let (env23, rt2) := env22.mkLam bv1 bv0 pwCodeNever
  let (env24, rt1) := env23.mkLam bv0 rt2 pwCodeNever
  let (env25, rhsTrue) := env24.mkLam eType0 rt1 pwCodeNever
  let (rr1, rStart) := env25.recRules.pushRule cidBoolFalse 0 0 rhsFalse (rflagPlain ||| rflagParamsBlind)
  let (rr2, _) := rr1.pushRule cidBoolTrue 0 0 rhsTrue (rflagPlain ||| rflagParamsBlind)
  let env26 := { env25 with recRules := rr2 }
  let env27 := installConstWithMasks env26 cidBoolRec (.role .boolRec) ckindRec hintOpaque false 0
    eBoolRecTy nullHandle (packHiLo16 3 3) (packRecRulesSlice rStart 2) 6 0 capBitNat
  -- 16: False : Prop (limit 7)
  let env28 := installConstWithMasks env27 cidFalse (.role .false) ckindInd hintOpaque false 0
    eProp nullHandle 0 0 7 0 capBitNat (0 : UInt32)
  -- 24, 26, 28, 29: Nat.add, Nat.mul, Nat.beq, Nat.ble (limits 8..11)
  let (env29, eNatBin) := env28.mkForallE eNat eNatToNat pwCodeNever
  let (env30, eNatToBool) := env29.mkForallE eNat eBool pwCodeNever
  let (env31, eNatCmp) := env30.mkForallE eNat eNatToBool pwCodeNever
  let capsNatOps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let env32 := installConstWithMasks env31 cidNatAdd (.role .natAdd) ckindDefn hintRegular false 0
    eNatBin nullHandle 1 0 8 0 capsNatOps
  let env33 := installConstWithMasks env32 cidNatMul (.role .natMul) ckindDefn hintRegular false 0
    eNatBin nullHandle 1 0 9 0 capsNatOps
  let env34 := installConstWithMasks env33 cidNatBeq (.role .natBeq) ckindDefn hintRegular false 0
    eNatCmp nullHandle 1 0 10 0 capsNatOps
  let env35 := installConstWithMasks env34 cidNatBle (.role .natBle) ckindDefn hintRegular false 0
    eNatCmp nullHandle 1 0 11 0 capsNatOps
  -- 64: Pair : Type 0 (struct with 2 Nat fields, ctor = 65: Pair.mk : Nat → Nat → Pair, limits 12..13)
  let cidPair : ConstId := 64
  let cidPairMk : ConstId := 65
  let (pt1, ptIdx) := env35.projTbls.pushTable cidPair cidPairMk 0 0 lvl1
    ((envEmptyU32 2).push eNat |>.push eNat)
    ((envEmptyU32 2).push lvl1 |>.push lvl1)
  let env36 := { env35 with projTbls := pt1 }
  let env37 := installConstWithMasks env36 cidPair (.id Address.zero) ckindInd hintOpaque false 0
    eType0 nullHandle indCapEta ptIdx 12 0 capsNatOps lvl1
  let (env38, ePair) := env37.mkConst0 cidPair
  let (env39, eNatToPair) := env38.mkForallE eNat ePair pwCodeNever
  let (env40, ePairMkTy) := env39.mkForallE eNat eNatToPair pwCodeNever
  let env41 := installConstWithMasks env40 cidPairMk (.id Address.zero) ckindCtor hintOpaque false 0
    ePairMkTy nullHandle (packHiLo16 0 2) cidPair 13 0 capsNatOps
  -- 66: myDef : Nat := 7 (limit 14, unfoldable regular height 1)
  let (env42, eSeven) := env41.mkNatLit 7
  let env43 := installConstWithMasks env42 (66 : ConstId) (.id Address.zero) ckindDefn hintRegular true 0
    eNat eSeven 1 0 14 0 capsNatOps
  -- 67: P : Nat → Prop (limit 15, type former returning Prop!)
  let (env44, eNatToProp) := env43.mkForallE eNat eProp pwCodeNever
  let env45 := installConstWithMasks env44 (67 : ConstId) (.id Address.zero) ckindInd hintOpaque false 0
    eNatToProp nullHandle 0 0 15 0 capsNatOps (0 : UInt32)
  -- 68: useP : ∀ (n : Nat) (h : P n), Nat (limit 16 — bit 0 = 1 (Nat), bit 1 = 0 (P n proof!))
  let (env46, eP) := env45.mkConst0 (67 : ConstId)
  let (env47, eP0) := env46.mkApp eP bv0
  let (env48, eUseP1) := env47.mkForallE eP0 eNat pwCodeNever
  let (env49, eUsePTy) := env48.mkForallE eNat eUseP1 pwCodeNever
  let env50 := installConstWithMasks env49 (68 : ConstId) (.id Address.zero) ckindAxiom hintOpaque false 0
    eUsePTy nullHandle 0 0 16 0 capsNatOps
  -- 69: p1 : P 7 (thm, limit 17, isProofFast!), 70: p2 : P 7 (thm, limit 18, isProofFast!)
  let (env51, eP7) := env50.mkApp eP eSeven
  let env52 := installConstWithMasks env51 (69 : ConstId) (.id Address.zero) ckindThm hintOpaque false 0
    eP7 eSeven 0 0 17 0 capsNatOps
  let env53 := installConstWithMasks env52 (70 : ConstId) (.id Address.zero) ckindThm hintOpaque false 0
    eP7 eSeven 0 0 18 0 capsNatOps
  -- 71: myOpaque : Nat := 7 (opaque, limit 19 — valOrOff MUST be forced to 0!)
  let env54 := installConstWithMasks env53 (71 : ConstId) (.id Address.zero) ckindOpaque hintOpaque true 0
    eNat eSeven 0 0 19 0 capsNatOps
  -- 72: futureDef : Nat := 99 (limit 50 — invisible at taskLimit = 25!)
  let (env55, e99) := env54.mkNatLit 99
  let env56 := installConstWithMasks env55 (72 : ConstId) (.id Address.zero) ckindDefn hintRegular true 0
    eNat e99 1 0 50 0 capsNatOps
  -- 3: Nat.rec : ∀ (C : Type 0), C → (Nat → C → C) → Nat → C (mI=3, rP=3, limit 20)
  let (env57, nr3) := env56.mkForallE eNat bv2 pwCodeNever
  let (env58, nrStep1) := env57.mkForallE bv1 bv2 pwCodeNever
  let (env59, nrStep) := env58.mkForallE eNat nrStep1 pwCodeNever
  let (env60, nr2) := env59.mkForallE nrStep nr3 pwCodeNever
  let (env61, nr1) := env60.mkForallE bv0 nr2 pwCodeNever
  let (env62, eNatRecTy) := env61.mkForallE eType0 nr1 pwCodeNever
  -- rhsZero = λ C z s, z
  let (env63, rz2) := env62.mkLam nrStep bv1 pwCodeNever
  let (env64, rz1) := env63.mkLam bv0 rz2 pwCodeNever
  let (env65, rhsZero) := env64.mkLam eType0 rz1 pwCodeNever
  let (rr3, nrStart) := env65.recRules.pushRule cidNatZero 0 0 rhsZero (rflagPlain ||| rflagParamsBlind)
  let env66 := { env65 with recRules := rr3 }
  let env67 := installConstWithMasks env66 cidNatRec (.role .natRec) ckindRec hintOpaque false 0
    eNatRecTy nullHandle (packHiLo16 3 3) (packRecRulesSlice nrStart 1) 20 0 capsNatOps
  -- 73: PropPair : Prop (struct with 2 `P 7` proof fields, ctor = 74, limits 21..22; exercises `.needProjCert`!)
  let cidPropPair : ConstId := 73
  let cidPropPairMk : ConstId := 74
  let (pt2, ptIdx2) := env67.projTbls.pushTable cidPropPair cidPropPairMk 0 0 (0 : UInt32)
    ((envEmptyU32 2).push eP7 |>.push eP7)
    ((envEmptyU32 2).push (0 : UInt32) |>.push (0 : UInt32))
  let env68 := { env67 with projTbls := pt2 }
  let env69 := installConstWithMasks env68 cidPropPair (.id Address.zero) ckindInd hintOpaque false 0
    eProp nullHandle indCapEta ptIdx2 21 0 capsNatOps (0 : UInt32)
  let (env70, ePropPair) := env69.mkConst0 cidPropPair
  let (env71, ePP1) := env70.mkForallE eP7 ePropPair pwCodeAlways
  let (env72, ePPMkTy) := env71.mkForallE eP7 ePP1 pwCodeAlways
  installConstWithMasks env72 cidPropPairMk (.id Address.zero) ckindCtor hintOpaque false 0
    ePPMkTy nullHandle (packHiLo16 0 2) cidPropPair 22 0 capsNatOps

/-- Test Case 1: `EpochMap32` & `EpochMap64` insert/hit/`reqLim`/`capsCompatible`/O(1) reset/wraparound. -/
def selfTestEpochMaps : UInt32 :=
  let m0 := EpochMap32.empty 32 8
  let capsA := packCapsSnap true false false false false false 1 (capBitNatOp 1)
  let capsB := packCapsSnap true true false false false false 2 (capBitNatOp 1 ||| capBitNatOp 3)
  let m1 := m0.insert 42 777 10 capsA 1
  -- Hit at limit 10 & capsA, hit at limit 20 & capsB, miss at limit 9, miss at caps 0, miss at epoch 2!
  let ok1 := m1.getRaw 42 1 10 capsA == 777
  let ok2 := m1.getRaw 42 1 20 capsB == 777
  let ok3 := m1.getRaw 42 1 9 capsB == notFound32
  let ok4 := m1.getRaw 42 1 20 0 == notFound32
  let ok5 := m1.getRaw 42 2 20 capsB == notFound32
  -- Wraparound test at maxEpoch32
  let m2 := m1.insert 42 888 5 capsA maxEpoch32
  let (epWrap, wrapped) := nextEpoch maxEpoch32
  let m3 := m2.clearStamps
  let ok6 := wrapped && epWrap == initEpoch32 && m3.getRaw 42 epWrap 20 capsB == notFound32
  -- EpochMap64 test with `< 2^63` packed keys
  let k64 := packPair30 12345 67890
  let g0 := EpochMap64.empty 32 8
  let g1 := g0.insert k64 1 15 capsA 1
  let ok7 := g1.getRaw k64 1 15 capsA == 1 && g1.getRaw k64 1 14 capsA == notFound32 &&
             g1.getRaw k64 2 20 capsB == notFound32
  if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 then 1 else 0

/-- Test Case 2: 64-bit split `(lo, hi)` `BVarMask` & sticky bit-63 overflow under 64 binders. -/
def selfTestBVarMask : UInt32 :=
  let (lo0, hi0) := bvarSingleMask32 0
  let (lo5, hi5) := bvarSingleMask32 5
  let (lo63, hi63) := bvarSingleMask32 63
  let (lo99, hi99) := bvarSingleMask32 99
  let ok1 := maskUsesBVar0 lo0 && hi0 == (0 : UInt32) && !maskUsesBVar0 lo5 && !maskIsClosed lo5 hi5
  let (dLo5, dHi5) := downMaskN32 5 lo5 hi5
  let ok2 := maskUsesBVar0 dLo5 && !maskHasOverflow dHi5
  let (dLo6, dHi6) := downMask32 dLo5 dHi5
  let ok3 := maskIsClosed dLo6 dHi6
  -- Sticky bit-63 overflow: even after 64 binders, bit 0 is STILL set (safe conservative!)
  let ok4 := lo63 == (0 : UInt32) && maskHasOverflow hi63 && maskHasOverflow hi99
  let (ovLo, ovHi) := downMaskN32 64 lo99 hi99
  let ok5 := maskUsesBVar0 ovLo && maskHasOverflow ovHi
  if ok1 && ok2 && ok3 && ok4 && ok5 then 1 else 0

/-- Test Case 3: `NonProofMask` & `blankHandle = 1` proof-blanking classifier. -/
def selfTestNonProofMask : UInt32 :=
  let env := mkSelfTestEnv
  let a := ConIxArena.ofEnv env 512 256
  -- Constant 68: `useP : ∀ (n : Nat) (h : P n), Nat`
  let npLo := env.consts.npMaskLoAt (68 : ConstId)
  let npHi := env.consts.npMaskHiAt (68 : ConstId)
  -- Arg 0 (`Nat`) MUST compare (`true`); Arg 1 (`P n`) is proof slot (`false`); Arg 63 sticky (`true`)!
  let ok1 := npMaskShouldCompare npLo npHi 0 && !npMaskShouldCompare npLo npHi 1 &&
             npMaskShouldCompare npLo npHi 63
  -- Closed `isProofFast` theorem `69` blanks to `blankHandle = 1` at slot 1, stays unblanked at slot 0!
  let (a1, ePrf) := a.mkConst0 (69 : ConstId) initEpoch32
  let (a2, eSeven) := a1.mkNatLit 7 initEpoch32
  let ok2 := isProofFastExpr a2 ePrf && !isProofFastExpr a2 eSeven
  let ok3 := blankProofArg a2 npLo npHi 1 ePrf == blankHandle &&
             blankProofArg a2 npLo npHi 0 ePrf == ePrf &&
             blankProofArg a2 npLo npHi 1 eSeven == eSeven
  -- Structural thm/opaque fence: `valOrOff` of thm `69` and opaque `71` MUST be `nullHandle = 0`!
  let ok4 := env.consts.valAt (69 : ConstId) == nullHandle &&
             env.consts.valAt (71 : ConstId) == nullHandle &&
             !cmetaCanUnfold (env.consts.meta0At (69 : ConstId)) &&
             !cmetaCanUnfold (env.consts.meta0At (71 : ConstId))
  if ok1 && ok2 && ok3 && ok4 then 1 else 0

/-- Test Case 4: `ScopedFVarTable` canonical reuse, strict monotonicity, let-reuse, O(1) reset. -/
def selfTestScopedFVar : UInt32 :=
  let env := mkSelfTestEnv
  let a0 := ConIxArena.ofEnv env 512 256
  let (a1, eNat) := a0.mkConst0 cidNat initEpoch32
  let (a2, eBool) := a1.mkConst0 cidBool initEpoch32
  let (a3, e7) := a2.mkNatLit 7 initEpoch32
  let t0 := ScopedFVarTable.empty 256 64
  -- Open binder 1 (`Nat`), then binder 2 (`Bool`), verify `0 < v1 < v2` and active lookup
  let (t1, r1) := t0.openBinder a3 eNat initEpoch32
  let (t2, r2) := t1.openBinder r1.arena eBool initEpoch32
  let ok1 := u32Lt 0 r1.fvarId && u32Lt r1.fvarId r2.fvarId &&
             t2.isActive r1.fvarId && t2.isActive r2.fvarId
  -- Close both and reopen same `(0, Nat)` → MUST reuse exact same `r1.fvarId` & `r1.fvarExpr`!
  let t3 := t2.closeBinder.closeBinder
  let ok2 := !t3.isActive r1.fvarId && !t3.isActive r2.fvarId
  let (t4, r1b) := t3.openBinder r2.arena eNat initEpoch32
  let ok3 := r1b.fvarId == r1.fvarId && r1b.fvarExpr == r1.fvarExpr
  -- Let-binder reuse
  let (t5, rl1) := t4.openLetBinder r1b.arena eNat e7 initEpoch32
  let t6 := t5.closeBinder
  let (t7, rl2) := t6.openLetBinder rl1.arena eNat e7 initEpoch32
  let ok4 := u32Lt r1b.fvarId rl1.fvarId && rl2.fvarId == rl1.fvarId
  -- O(1) reset
  let t8 := t7.resetSession
  let ok5 := t8.activeDepth == 0 && t8.nextFVarId == 1
  if ok1 && ok2 && ok3 && ok4 && ok5 then 1 else 0

/-- Test Case 5: `wmRun` β-reduction (`Red.betaGate`), ζ-reduction (`allowZeta` gating), δ-reduction. -/
def selfTestMachineBetaZetaDelta : UInt32 :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let st0 := WmState.ofEnv env 25 caps 1024
  let ep := st0.curEpoch
  let (a1, eNat) := st0.arena.mkConst0 cidNat ep
  let (a2, bv0) := a1.mkBVar 0 ep
  let (a3, e42) := a2.mkNatLit 42 ep
  let (a4, e99) := a3.mkNatLit 99 ep
  -- β: `(λ x : Nat, x) 42 ↦ 42` AND unused-arg `(λ x : Nat, 99) 42 ↦ 99`
  let (a5, lamId) := a4.mkLam eNat bv0 pwCodeNever ep
  let (a6, appId) := a5.mkApp lamId e42 ep
  let (a7, lamConst) := a6.mkLam eNat e99 pwCodeNever ep
  let (a8, appConst) := a7.mkApp lamConst e42 ep
  let (st1, r1) := wmRun 128 false false { st0 with arena := a8 } appId
  let (st2, r2) := wmRun 128 false false st1 appConst
  let okBeta := st1.arena.exprNatVal r1 == 42 && st2.arena.exprNatVal r2 == 99
  -- ζ: `let x : Nat := 42; x` reduces under `allowZeta = true`, fails closed under `allowZeta = false`!
  let (a9, letE) := st2.arena.mkLetE eNat e42 bv0 ep
  let (st3, rZOn) := wmRun 128 false true { st2 with arena := a9 } letE
  let (st4, rZOff) := wmRun 128 false false st3 letE
  let okZeta := st3.arena.exprNatVal rZOn == 42 && rZOff == fallbackSentinel32
  -- δ: `myDef` (66, limit 14 < 25) unfolds to `7`; `myOpaque` (71) & `futureDef` (72, limit 50 ≥ 25) stay stuck!
  let (a10, eMyDef) := st4.arena.mkConst0 (66 : ConstId) ep
  let (a11, eMyOpq) := a10.mkConst0 (71 : ConstId) ep
  let (a12, eFut) := a11.mkConst0 (72 : ConstId) ep
  let (st5, rD1) := wmRun 128 true false { st4 with arena := a12 } eMyDef
  let (st6, rD2) := wmRun 128 true false st5 eMyOpq
  let (_, rD3) := wmRun 128 true false st6 eFut
  let okDelta := st5.arena.exprNatVal rD1 == 7 && rD2 == eMyOpq && rD3 == eFut
  if okBeta && okZeta && okDelta then 1 else 0

/-- Test Case 6: `wmRun` `Nat` acceleration (`succ`, `add`, `mul`, `beq`, `ble`, BigNat `≥ 2^64`, cap gating). -/
def selfTestMachineNat : UInt32 :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let st0 := WmState.ofEnv env 25 caps 1024
  let ep := st0.curEpoch
  let (a1, eSucc) := st0.arena.mkConst0 cidNatSucc ep
  let (a2, eAdd) := a1.mkConst0 cidNatAdd ep
  let (a3, eMul) := a2.mkConst0 cidNatMul ep
  let (a4, eBeq) := a3.mkConst0 cidNatBeq ep
  let (a5, e10) := a4.mkNatLit 10 ep
  let (a6, e32) := a5.mkNatLit 32 ep
  let (a7, big1) := a6.mkNatLit (Nat.shiftLeft 1 70) ep
  let (a8, s10) := a7.mkApp eSucc e10 ep
  let (a9, add1) := a8.mkApp eAdd e10 ep
  let (a10, add2) := a9.mkApp add1 e32 ep
  let (a12, mulA) := a10.mkApp eMul big1 ep
  let (a13, mulB) := a12.mkApp mulA e10 ep
  let (a14, beqA) := a13.mkApp eBeq e10 ep
  let (a15, beqB) := a14.mkApp beqA e10 ep
  let (st1, rSucc) := wmRun 128 false false { st0 with arena := a15 } s10
  let (st2, rAdd) := wmRun 128 false false st1 add2
  let (st3, rMul) := wmRun 128 false false st2 mulB
  let (st4, rBeq) := wmRun 128 false false st3 beqB
  let ok1 := st1.arena.exprNatVal rSucc == 11 &&
             st2.arena.exprNatVal rAdd == 42 &&
             Nat.beq (st3.arena.exprNatVal rMul) (Nat.shiftLeft 1 70 * 10) &&
             st4.arena.exprTag rBeq == etagConst0 && st4.arena.exprArg0 rBeq == cidBoolTrue
  -- When caps = 0 (no `hasNat`/ops), `Nat.add 10 32` MUST NOT accelerate!
  let stNoCap := { st4 with taskCaps := (0 : UInt32) }
  let (st5, rNoCap) := wmRun 128 false false stNoCap add2
  let ok2 := st5.arena.exprTag rNoCap == etagApp
  if ok1 && ok2 then 1 else 0

/-- Test Case 7: `wmRun` `wmProj` (reducing & stuck non-looping) + `wmIota` (`Bool.rec` & `Nat.rec` on `0`). -/
def selfTestMachineProjIota : UInt32 :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let st0 := WmState.ofEnv env 25 caps 1024
  let ep := st0.curEpoch
  let (a1, ePairMk) := st0.arena.mkConst0 (65 : ConstId) ep
  let (a2, e11) := a1.mkNatLit 11 ep
  let (a3, e22) := a2.mkNatLit 22 ep
  let (a4, pm1) := a3.mkApp ePairMk e11 ep
  let (a5, pair) := a4.mkApp pm1 e22 ep
  let (a6, prj0) := a5.mkProj (64 : ConstId) 0 pair ep
  let (a7, prj1) := a6.mkProj (64 : ConstId) 1 pair ep
  -- Stuck projection on neutral `fvar` MUST NOT loop!
  let (a8, ePairTy) := a7.mkConst0 (64 : ConstId) ep
  let (a9, fv) := a8.mkFVar 1 ePairTy ep
  let (a10, stuckPrj) := a9.mkProj (64 : ConstId) 0 fv ep
  let (st1, r0) := wmRun 128 true false { st0 with arena := a10 } prj0
  let (st2, r1) := wmRun 128 true false st1 prj1
  let (st3, rStuck) := wmRun 128 true false st2 stuckPrj
  let okProj := st1.arena.exprNatVal r0 == 11 &&
                st2.arena.exprNatVal r1 == 22 &&
                st3.arena.exprTag rStuck == etagProj
  -- `Bool.rec Nat 11 22 Bool.true ↦ 22`, `Bool.rec Nat 11 22 Bool.false ↦ 11`
  let (a11, eBoolRec) := st3.arena.mkConst0 cidBoolRec ep
  let (a12, eNat) := a11.mkConst0 cidNat ep
  let (a13, eTrue) := a12.mkConst0 cidBoolTrue ep
  let (a14, eFalse) := a13.mkConst0 cidBoolFalse ep
  let (a15, b1) := a14.mkApp eBoolRec eNat ep
  let (a16, b2) := a15.mkApp b1 e11 ep
  let (a17, b3) := a16.mkApp b2 e22 ep
  let (a18, bT) := a17.mkApp b3 eTrue ep
  let (a19, bF) := a18.mkApp b3 eFalse ep
  let (st4, rBT) := wmRun 128 true false { st3 with arena := a19 } bT
  let (st5, rBF) := wmRun 128 true false st4 bF
  -- `Nat.rec Nat 11 (λ n ih, ih) 0 ↦ 11` (tests `wmNatLitToCtor`!)
  let (a20, eNatRec) := st5.arena.mkConst0 cidNatRec ep
  let (a21, eZeroLit) := a20.mkNatLit 0 ep
  let (a22, bv0) := a21.mkBVar 0 ep
  let (a23, sLam1) := a22.mkLam eNat bv0 pwCodeNever ep
  let (a24, sLam) := a23.mkLam eNat sLam1 pwCodeNever ep
  let (a25, nr1) := a24.mkApp eNatRec eNat ep
  let (a26, nr2) := a25.mkApp nr1 e11 ep
  let (a27, nr3) := a26.mkApp nr2 sLam ep
  let (a28, nr4) := a27.mkApp nr3 eZeroLit ep
  let (st6, rNZ) := wmRun 128 true false { st5 with arena := a28 } nr4
  let okIota := st4.arena.exprNatVal rBT == 22 &&
                st5.arena.exprNatVal rBF == 11 &&
                st6.arena.exprNatVal rNZ == 11
  if okProj && okIota then 1 else 0

/-- Test Case 8: `inferKhm` + `defEqKhm` positive ACCEPT tests (lazy spine, proof-blanked `npMask`, `η`, `checkValTaskFast`). -/
def selfTestFastAccept : UInt32 :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let w0 := ConIxWorker.ofEnv env 1024 512 256
  let w1 := w0.beginTask 25 caps
  let ep := w1.curEpoch
  let (a1, eNat) := w1.arena.mkConst0 cidNat ep
  let (a2, bv0) := a1.mkBVar 0 ep
  let (a3, bv1) := a2.mkBVar 1 ep
  let (a4, e3) := a3.mkNatLit 3 ep
  let (a5, e5) := a4.mkNatLit 5 ep
  let (a6, e7) := a5.mkNatLit 7 ep
  -- 1. Lazy 2-arg spine: `(λ (x y : Nat), x) 3 5 : Nat`
  let (a7, lam1) := a6.mkLam eNat bv1 pwCodeNever ep
  let (a8, lam2) := a7.mkLam eNat lam1 pwCodeNever ep
  let (a9, ap1) := a8.mkApp lam2 e3 ep
  let (a10, ap2) := a9.mkApp ap1 e5 ep
  let (w2, okSpine) := checkValTaskFast { w1 with arena := a10 } 25 caps false eNat ap2 256
  -- 2. Proof-blanked masked `defEqKhm`: `useP 7 p1 ≡ useP myDef p2` (distinct proof terms `p1 ≠ p2`!)
  let (a11, eUseP) := w2.arena.mkConst0 (68 : ConstId) ep
  let (a12, eMyDef) := a11.mkConst0 (66 : ConstId) ep
  let (a13, eP1) := a12.mkConst0 (69 : ConstId) ep
  let (a14, eP2) := a13.mkConst0 (70 : ConstId) ep
  let (a15, u1a) := a14.mkApp eUseP e7 ep
  let (a16, u1b) := a15.mkApp u1a eP1 ep
  let (a17, u2a) := a16.mkApp eUseP eMyDef ep
  let (a18, u2b) := a17.mkApp u2a eP2 ep
  let (w3, okMasked) := defEqKhm 256 ({ w2 with arena := a18 }.beginTask 25 caps) u1b u2b
  -- 3. Function `η`: `(λ x : Nat, Nat.succ x) ≡ Nat.succ`
  let (a19, eSucc) := w3.arena.mkConst0 cidNatSucc ep
  let (a20, eSuccB0) := a19.mkApp eSucc bv0 ep
  let (a21, eEtaLam) := a20.mkLam eNat eSuccB0 pwCodeNever ep
  let (w4, okEta) := defEqKhm 256 ({ w3 with arena := a21 }.beginTask 25 caps) eEtaLam eSucc
  -- 4. Theorem `checkValTaskFast`: `thm ok : P 7 := p1` MUST ACCEPT!
  let (a22, eP) := w4.arena.mkConst0 (67 : ConstId) ep
  let (a23, eP7) := a22.mkApp eP e7 ep
  let (w5, okThm) := checkValTaskFast { w4 with arena := a23 } 25 caps true eP7 eP1 256
  -- 5. Certified non-`.never` β-reduction (`Red.beta` via `.needBeta`): `(λ h : P 7, h) p1 ≡ p1`!
  let (a24, lamPrf) := w5.arena.mkLam eP7 bv0 pwCodeAlways ep
  let (a25, appPrf) := a24.mkApp lamPrf eP1 ep
  let (w6, rCertBeta) := whnfKhm 256 false ({ w5 with arena := a25 }.beginTask 25 caps) appPrf
  let okCertBeta := rCertBeta == eP1
  -- 6. Polymorphic identity: `(λ (α : Type 0) (x : α), x) Nat 7 : Nat`!
  let (a26, lvl1) := w6.arena.mkLvlSucc (0 : UInt32) ep
  let (a27, eType0) := a26.mkSort lvl1 ep
  let (a28, polyInner) := a27.mkLam bv0 bv0 pwCodeNever ep
  let (a29, polyId) := a28.mkLam eType0 polyInner pwCodeNever ep
  let (a30, pi1) := a29.mkApp polyId eNat ep
  let (a31, pi2) := a30.mkApp pi1 e7 ep
  let (w7, okPoly) := checkValTaskFast { w6 with arena := a31 } 25 caps false eNat pi2 256
  -- 7. Certified `.needProjCert` (`PropPair.mk p1 p2` where ctor binders have `pwCodeAlways`!)
  --    + `Infer.proj` on `Pair` & `PropPair`!
  let (a32, ePPMk) := w7.arena.mkConst0 (74 : ConstId) ep
  let (a33, pp1) := a32.mkApp ePPMk eP1 ep
  let (a34, pp2) := a33.mkApp pp1 eP2 ep
  let (a35, ppPrj0) := a34.mkProj (73 : ConstId) 0 pp2 ep
  let (a36, ppPrj1) := a35.mkProj (73 : ConstId) 1 pp2 ep
  let (w8, rPP0) := whnfKhm 256 true ({ w7 with arena := a36 }.beginTask 25 caps) ppPrj0
  let (w9, rPP1) := whnfKhm 256 true w8 ppPrj1
  let (_, okProjInfer) := checkValTaskFast w9 25 caps true eP7 ppPrj0 256
  let okCertProj := rPP0 == eP1 && rPP1 == eP2 && okProjInfer == acceptVerdict32
  if okSpine == acceptVerdict32 && okMasked == acceptVerdict32 &&
     okEta == acceptVerdict32 && okThm == acceptVerdict32 &&
     okCertBeta && okPoly == acceptVerdict32 && okCertProj then 1 else 0

/-- Test Case 9: Fail-closed security tests — MUST reject (`0`) `Prop : Prop`, `False`,
ill-typed unused `let`, future constant visibility, and non-`Prop` theorem! -/
def selfTestFastReject : UInt32 :=
  let env := mkSelfTestEnv
  let caps := packCapsSnap true false false false false false 4
    (capBitNatOp 1 ||| capBitNatOp 3 ||| capBitNatOp 5 ||| capBitNatOp 6)
  let w0 := ConIxWorker.ofEnv env 1024 512 256
  let ep := w0.curEpoch
  let (a1, eProp) := w0.arena.mkSort (0 : UInt32) ep
  let (a2, eNat) := a1.mkConst0 cidNat ep
  let (a3, eFalse) := a2.mkConst0 cidFalse ep
  let (a4, eTrue) := a3.mkConst0 cidBoolTrue ep
  let (a5, e0) := a4.mkNatLit 0 ep
  let (a6, eFut) := a5.mkConst0 (72 : ConstId) ep
  -- 1. `Prop : Prop` (`Sort 0 : Sort 0`) MUST return `0`!
  let (w1, rPropProp) := checkValTaskFast { w0 with arena := a6 } 25 caps false eProp eProp 256
  -- 2. Bogus proof of `False` (`0 : False` and `Prop : False`) MUST return `0`!
  let (w2, rFalse1) := checkValTaskFast w1 25 caps true eFalse e0 256
  let (w3, rFalse2) := checkValTaskFast w2 25 caps true eFalse eProp 256
  -- 3. Ill-typed unused `let y : Nat := Bool.true; 0` MUST return `0`!
  let (a7, badLet) := w3.arena.mkLetE eNat eTrue e0 ep
  let (w4, rBadLet) := checkValTaskFast { w3 with arena := a7 } 25 caps false eNat badLet 256
  -- 4. Future constant `futureDef` (limit 50) referenced at `taskLimit = 25` MUST return `0`!
  let (w5, rFuture) := checkValTaskFast w4 25 caps false eNat eFut 256
  -- 5. Non-`Prop` theorem (`thm bad : Nat := 0`) MUST return `0`!
  let (_, rNonPropThm) := checkValTaskFast w5 25 caps true eNat e0 256
  if rPropProp == fallbackVerdict32 && rFalse1 == fallbackVerdict32 &&
     rFalse2 == fallbackVerdict32 && rBadLet == fallbackVerdict32 &&
     rFuture == fallbackVerdict32 && rNonPropThm == fallbackVerdict32 then 1 else 0

/-- Pure total self-test harness (`caseId = 0` runs all 9 cases; `1..9` run individual cases).
Returns `1` on PASS, `0` on FAIL (zero `String`, zero `IO`, `IxCC`-compilable). -/
def conIxSelfTest (caseId : UInt32) : UInt32 :=
  if caseId == (1 : UInt32) then selfTestEpochMaps
  else if caseId == (2 : UInt32) then selfTestBVarMask
  else if caseId == (3 : UInt32) then selfTestNonProofMask
  else if caseId == (4 : UInt32) then selfTestScopedFVar
  else if caseId == (5 : UInt32) then selfTestMachineBetaZetaDelta
  else if caseId == (6 : UInt32) then selfTestMachineNat
  else if caseId == (7 : UInt32) then selfTestMachineProjIota
  else if caseId == (8 : UInt32) then selfTestFastAccept
  else if caseId == (9 : UInt32) then selfTestFastReject
  else if caseId == (0 : UInt32) then
    if selfTestEpochMaps == (1 : UInt32) &&
       selfTestBVarMask == (1 : UInt32) &&
       selfTestNonProofMask == (1 : UInt32) &&
       selfTestScopedFVar == (1 : UInt32) &&
       selfTestMachineBetaZetaDelta == (1 : UInt32) &&
       selfTestMachineNat == (1 : UInt32) &&
       selfTestMachineProjIota == (1 : UInt32) &&
       selfTestFastAccept == (1 : UInt32) &&
       selfTestFastReject == (1 : UInt32) then (1 : UInt32)
    else (0 : UInt32)
  else (0 : UInt32)

end Ix.ConIx
