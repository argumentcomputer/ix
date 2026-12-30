module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ScopedFVar

@[expose] public section

/-!
# Pre-Allocated L2-Resident Krivine Head Machine (`IxCK.ConIx.Machine`)

Implements the `ConIx-KHM` head-reduction engine (`con-ix-06-design.md` §1–§2):
* **L2-resident `WmArea` (`~92 KiB` flat `.packed .w32` stacks):**
  - `argStack` (`32 KiB`): pending application spine arguments (LIFO)
  - `envExprs` (`32 KiB`): fused parallel `bvar` substitution environment (LIFO)
  - `projStruct` / `projField` / `projArgMark` (`24 KiB`): pending `.proj` continuations
  - `lvlBuf` (`4 KiB`): scratch universe-level buffer (zero heap allocation)
* **Six 1-to-1 `IxCK.Rules.Red` reduction mechanisms:**
  - `wmBeta`: gated on `pwCode == pwCodeNever` (`Red.betaGate`, zero cost) or
    resumable `.needBeta` for certified `Infer .io + DefEq` (`Red.beta`)
  - `wmZeta`: `letE` reduction ONLY when `allowZeta = true` (annotated kernel mode
    sets `allowZeta = false` matching `IxCK.Kernel.Core.lean:1217`)
  - `wmDelta`: `defn`-only unfolding gated strictly on `declLimit < taskLimit` and
    `canUnfold = true` (`Red.delta`, zero `AnTT` mutable `unfolded_bodies` cache!)
  - `wmNatLit`: `Nat.succ` (`Red.natSucc`), `Nat.pred` (`Red.natPred`), all 14 binary
    `Nat` ops (`Red.natOp`, DoS-guarded `2^24` matching `natOpResultExec`), and
    `Nat`-literal major expansion (`Red.natLit`), strictly gated on `taskCaps`
  - `wmProj`: structural projection `proj_i (ctor p⃗ x⃗) ↦ x_i` (`Red.projArg` + `Red.proj`),
    checking `FireSem` and licensed telescope `Certs` (`slotsNever` fast path or `.needProjCert`)
  - `wmIota`: recursor ι-reduction (`Red.iota`) with `slotsNever` / `paramsBlind` fast path
    and resumable `.needIotaCert` for certified non-`.never` / param / index obligations
  - `wmRun` / `wmRunStep`: main Krivine Head Machine loop (zero closures, first-order,
    total `Nat`-fueled, `IxCC --rc on --opt --nat-cells` ready).
-/

set_option autoImplicit false

namespace Ix.ConIx

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## L2-Resident Pre-Allocated `WmArea` Stack (`~92 KiB`, `.packed .w32`) -/

/-- Pre-allocated L2-resident flat `Array UInt32` stack workspace for the Krivine
Head Machine and lazy `(ExprId, EnvOff)` application-spine typing.
Mutated exclusively in-place via `Array.setIfInBounds` (`rc == 1`, zero heap allocs). -/
structure WmArea where
  argStack    : Array UInt32
  argSp       : UInt32
  argCap      : UInt32
  envExprs    : Array UInt32
  envSp       : UInt32
  envCap      : UInt32
  projStruct  : Array UInt32
  projField   : Array UInt32
  projArgMark : Array UInt32
  projSp      : UInt32
  projCap     : UInt32
  lvlBuf      : Array UInt32
  lvlSp       : UInt32
  lvlCap      : UInt32
  deriving Inhabited

namespace WmArea

def empty (argCap : Nat := 8192) (envCap : Nat := 8192)
    (projCap : Nat := 2048) (lvlCap : Nat := 1024) : WmArea :=
  let ac := if Nat.blt argCap 64 then 64 else argCap
  let ec := if Nat.blt envCap 64 then 64 else envCap
  let pc := if Nat.blt projCap 32 then 32 else projCap
  let lc := if Nat.blt lvlCap 32 then 32 else lvlCap
  { argStack    := mkFill32 ac nullHandle
    argSp       := (0 : UInt32)
    argCap      := UInt32.ofNat ac
    envExprs    := mkFill32 ec nullHandle
    envSp       := (0 : UInt32)
    envCap      := UInt32.ofNat ec
    projStruct  := mkFill32 pc (0 : UInt32)
    projField   := mkFill32 pc (0 : UInt32)
    projArgMark := mkFill32 pc (0 : UInt32)
    projSp      := (0 : UInt32)
    projCap     := UInt32.ofNat pc
    lvlBuf      := mkFill32 lc (0 : UInt32)
    lvlSp       := (0 : UInt32)
    lvlCap      := UInt32.ofNat lc }

/-- `O(1)` reset of all four stack pointers (4 scalar stores, zero `memset`). -/
@[inline] def reset (w : WmArea) : WmArea :=
  { w with
    argSp  := (0 : UInt32)
    envSp  := (0 : UInt32)
    projSp := (0 : UInt32)
    lvlSp  := (0 : UInt32) }

@[inline] def pushArg (w : WmArea) (e : ExprId) : WmArea × Bool :=
  if u32Le w.argCap w.argSp then (w, false)
  else
    let idx := w.argSp.toNat
    let ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩ := w
    (⟨aS.setIfInBounds idx (e ||| (0 : UInt32)), aSp + (1 : UInt32), aC,
      eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩, true)

@[inline] def argAt (w : WmArea) (idx : UInt32) : ExprId :=
  (w.argStack.getD idx.toNat nullHandle) ||| (0 : UInt32)

@[inline] def popArg (w : WmArea) : WmArea × ExprId :=
  if w.argSp == (0 : UInt32) then (w, nullHandle)
  else
    let top := w.argSp - (1 : UInt32)
    let v := (w.argStack.getD top.toNat nullHandle) ||| (0 : UInt32)
    ({ w with argSp := top }, v)

@[inline] def setArgSp (w : WmArea) (sp : UInt32) : WmArea :=
  { w with argSp := sp }

@[inline] def pushEnv (w : WmArea) (e : ExprId) : WmArea × Bool :=
  if u32Le w.envCap w.envSp then (w, false)
  else
    let idx := w.envSp.toNat
    let ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩ := w
    (⟨aS, aSp, aC,
      eS.setIfInBounds idx (e ||| (0 : UInt32)), eSp + (1 : UInt32), eC,
      pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩, true)

@[inline] def envAt (w : WmArea) (idx : UInt32) : ExprId :=
  (w.envExprs.getD idx.toNat nullHandle) ||| (0 : UInt32)

@[inline] def setEnvSp (w : WmArea) (sp : UInt32) : WmArea :=
  { w with envSp := sp }

@[inline] def pushProj (w : WmArea) (structCid fieldIdx argMark : UInt32) : WmArea × Bool :=
  if u32Le w.projCap w.projSp then (w, false)
  else
    let idx := w.projSp.toNat
    let ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩ := w
    (⟨aS, aSp, aC, eS, eSp, eC,
      pSt.setIfInBounds idx (structCid ||| (0 : UInt32)),
      pFd.setIfInBounds idx (fieldIdx ||| (0 : UInt32)),
      pMk.setIfInBounds idx (argMark ||| (0 : UInt32)),
      pSp + (1 : UInt32), pC, lB, lSp, lC⟩, true)

@[inline] def setProjSp (w : WmArea) (sp : UInt32) : WmArea :=
  { w with projSp := sp }

@[inline] def pushLvl (w : WmArea) (u : LevelId) : WmArea × Bool :=
  if u32Le w.lvlCap w.lvlSp then (w, false)
  else
    let idx := w.lvlSp.toNat
    let ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩ := w
    (⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC,
      lB.setIfInBounds idx (u ||| (0 : UInt32)), lSp + (1 : UInt32), lC⟩, true)

@[inline] def lvlAt (w : WmArea) (idx : UInt32) : LevelId :=
  (w.lvlBuf.getD idx.toNat (0 : UInt32)) ||| (0 : UInt32)

@[inline] def setLvlSp (w : WmArea) (sp : UInt32) : WmArea :=
  { w with lvlSp := sp }

/-- Structural invariant of `WmArea` for Track 3 (`IxCK.ConIx.Verify.MachineRed`). -/
def WellFormed (w : WmArea) : Prop :=
  w.argSp.toNat ≤ w.argCap.toNat ∧
  w.argStack.size = w.argCap.toNat ∧
  w.envSp.toNat ≤ w.envCap.toNat ∧
  w.envExprs.size = w.envCap.toNat ∧
  w.projSp.toNat ≤ w.projCap.toNat ∧
  w.projStruct.size = w.projCap.toNat ∧
  w.projField.size = w.projCap.toNat ∧
  w.projArgMark.size = w.projCap.toNat ∧
  w.lvlSp.toNat ≤ w.lvlCap.toNat ∧
  w.lvlBuf.size = w.lvlCap.toNat

end WmArea

/-! ## Standalone Machine State (`WmState`) -/

/-- Minimal machine state threaded through `Machine.lean` (zero `Fast.lean` coupling). -/
structure WmState where
  arena      : ConIxArena
  wm         : WmArea
  rawWhnfC   : EpochMap32
  deltaC     : EpochMap32
  instC      : EpochMap64
  lvlLeqC    : EpochMap64
  curEpoch   : UInt32
  taskLimit  : UInt32
  taskCaps   : UInt32
  maxReadLim : UInt32
  deriving Inhabited

namespace WmState

def ofEnv (env : ConIxEnv) (taskLimit taskCaps : UInt32)
    (scratchExprCap : Nat := 16384) : WmState :=
  { arena      := ConIxArena.ofEnv env scratchExprCap 4096
    wm         := WmArea.empty 4096 4096 1024 512
    rawWhnfC   := EpochMap32.empty 512 7
    deltaC     := EpochMap32.empty 512 8
    instC      := EpochMap64.empty 512 6
    lvlLeqC    := EpochMap64.empty 2048 8
    curEpoch   := initEpoch32
    taskLimit
    taskCaps
    maxReadLim := (0 : UInt32) }

@[inline] def noteReadLim (st : WmState) (lim : UInt32) : WmState :=
  if u32Le lim st.maxReadLim then st
  else { st with maxReadLim := lim }

/-- Linear (`rc = 0`) `lvlLeqC.insertSession` update on `WmState`. -/
@[inline] abbrev insertLvlLeqC (st : WmState) (key : UInt64) (val : UInt32) : WmState :=
  let ar := st.arena; let wm := st.wm; let rwc := st.rawWhnfC; let dc := st.deltaC
  let ic := st.instC; let ll := st.lvlLeqC
  let ep := st.curEpoch; let tl := st.taskLimit; let tc := st.taskCaps; let mrl := st.maxReadLim
  ⟨ar, wm, rwc, dc, ic, ll.insertSession key val ep, ep, tl, tc, mrl⟩

/-- Linear (`rc = 0`) `rawWhnfC.insert` update on `WmState`. -/
@[inline] abbrev insertRawWhnfC (st : WmState) (arg w0 subReq savedLim : UInt32) : WmState :=
  let ar := st.arena; let wm := st.wm; let rwc := st.rawWhnfC; let dc := st.deltaC
  let ic := st.instC; let ll := st.lvlLeqC
  let ep := st.curEpoch; let tl := st.taskLimit; let tc := st.taskCaps
  ⟨ar, wm, rwc.insert arg w0 subReq tc ep, dc, ic, ll, ep, tl, tc, u32Max savedLim subReq⟩

/-- Linear (`rc = 0`) `arena.mkNatLit` on `WmState`. -/
@[inline] abbrev withMkNatLit (st : WmState) (n : Nat) : WmState × ExprId :=
  let ar := st.arena; let wm := st.wm; let rwc := st.rawWhnfC; let dc := st.deltaC
  let ic := st.instC; let ll := st.lvlLeqC
  let ep := st.curEpoch; let tl := st.taskLimit; let tc := st.taskCaps; let mrl := st.maxReadLim
  let (a1, r) := ar.mkNatLit n ep
  (⟨a1, wm, rwc, dc, ic, ll, ep, tl, tc, mrl⟩, r)

/-- Linear (`rc = 0`) `arena.mkConst0` on `WmState`. -/
@[inline] abbrev withMkConst0 (st : WmState) (cid : ConstId) : WmState × ExprId :=
  let ar := st.arena; let wm := st.wm; let rwc := st.rawWhnfC; let dc := st.deltaC
  let ic := st.instC; let ll := st.lvlLeqC
  let ep := st.curEpoch; let tl := st.taskLimit; let tc := st.taskCaps; let mrl := st.maxReadLim
  let (a1, r) := ar.mkConst0 cid ep
  (⟨a1, wm, rwc, dc, ic, ll, ep, tl, tc, mrl⟩, r)

end WmState

/-! ## Universe Level Operations (`lvlInst`, `lvlSubstParam`, `lvlLeq`, `lvlIsEquiv`) -/

def peelLvlSuccLoop (a : ConIxArena) : Nat → LevelId → Nat → LevelId × Nat
  | 0, u, acc => (u, acc)
  | fuel + 1, u, acc =>
    if a.lvlTag u == ltagSucc then peelLvlSuccLoop a fuel (a.lvlArg0 u) (acc + 1)
    else (u, acc)

@[inline] def peelLvlSucc (a : ConIxArena) (u : LevelId) : LevelId × Nat :=
  peelLvlSuccLoop a 256 u 0

/-- Instantiate universe parameter `p` with `lvlBuf[lvlBase + p]` inside level `u`. -/
def lvlInstFromBufGo (wm : WmArea) (lvlBase lvlLen epoch : UInt32) :
    Nat → ConIxArena → LevelId → ConIxArena × LevelId
  | 0, a, _ => (a, fallbackSentinel32)
  | fuel + 1, a, u =>
    if !a.lvlHasParam u then (a, u)
    else
      let t := a.lvlTag u
      if t == ltagParam then
        let idx := a.lvlArg0 u
        if u32Lt idx lvlLen then (a, wm.lvlAt (lvlBase + idx)) else (a, u)
      else if t == ltagSucc then
        let (a1, inner) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a (a.lvlArg0 u)
        if isSentinel32 inner then (a1, inner) else a1.mkLvlSucc inner epoch
      else if t == ltagMax then
        let u0 := a.lvlArg0 u
        let u1 := a.lvlArg1 u
        let (a1, l0) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a u0
        if isSentinel32 l0 then (a1, l0)
        else
          let (a2, l1) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 u1
          if isSentinel32 l1 then (a2, l1) else a2.mkLvlMax l0 l1 epoch
      else if t == ltagIMax then
        let u0 := a.lvlArg0 u
        let u1 := a.lvlArg1 u
        let (a1, l0) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a u0
        if isSentinel32 l0 then (a1, l0)
        else
          let (a2, l1) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 u1
          if isSentinel32 l1 then (a2, l1) else a2.mkLvlIMax l0 l1 epoch
      else (a, u)

/-- Substitute universe parameter `p ↦ rep` inside level `u`. -/
def lvlSubstParamGo (p rep epoch : UInt32) :
    Nat → ConIxArena → LevelId → ConIxArena × LevelId
  | 0, a, _ => (a, fallbackSentinel32)
  | fuel + 1, a, u =>
    if !a.lvlHasParam u then (a, u)
    else
      let t := a.lvlTag u
      if t == ltagParam then
        if a.lvlArg0 u == p then (a, rep) else (a, u)
      else if t == ltagSucc then
        let (a1, inner) := lvlSubstParamGo p rep epoch fuel a (a.lvlArg0 u)
        if isSentinel32 inner then (a1, inner) else a1.mkLvlSucc inner epoch
      else if t == ltagMax then
        let u0 := a.lvlArg0 u
        let u1 := a.lvlArg1 u
        let (a1, l0) := lvlSubstParamGo p rep epoch fuel a u0
        if isSentinel32 l0 then (a1, l0)
        else
          let (a2, l1) := lvlSubstParamGo p rep epoch fuel a1 u1
          if isSentinel32 l1 then (a2, l1) else a2.mkLvlMax l0 l1 epoch
      else if t == ltagIMax then
        let u0 := a.lvlArg0 u
        let u1 := a.lvlArg1 u
        let (a1, l0) := lvlSubstParamGo p rep epoch fuel a u0
        if isSentinel32 l0 then (a1, l0)
        else
          let (a2, l1) := lvlSubstParamGo p rep epoch fuel a1 u1
          if isSentinel32 l1 then (a2, l1) else a2.mkLvlIMax l0 l1 epoch
      else (a, u)

/-- Find a parameter whose replacement by `succ p` forces `u` to become `neverZero`. -/
def firstNeverZeroTrigger (a : ConIxArena) : Nat → LevelId → UInt32
  | 0, _ => notFound32
  | fuel + 1, u =>
    if !a.lvlHasParam u then notFound32
    else
      let t := a.lvlTag u
      if t == ltagParam then a.lvlArg0 u
      else if t == ltagMax then
        let p0 := firstNeverZeroTrigger a fuel (a.lvlArg0 u)
        if p0 != notFound32 then p0 else firstNeverZeroTrigger a fuel (a.lvlArg1 u)
      else if t == ltagIMax then
        firstNeverZeroTrigger a fuel (a.lvlArg1 u)
      else notFound32

/-- Find a parameter governing an `imax` inside `u` (`notFound32` if none). -/
def findIMaxParam (a : ConIxArena) : Nat → LevelId → UInt32
  | 0, _ => notFound32
  | fuel + 1, u =>
    if !a.lvlHasParam u then notFound32
    else
      let t := a.lvlTag u
      if t == ltagIMax then firstNeverZeroTrigger a fuel (a.lvlArg1 u)
      else if t == ltagSucc then findIMaxParam a fuel (a.lvlArg0 u)
      else if t == ltagMax then
        let p0 := findIMaxParam a fuel (a.lvlArg0 u)
        if p0 != notFound32 then p0 else findIMaxParam a fuel (a.lvlArg1 u)
      else notFound32

/-- Whether `(u, v, ku, kv)` fits in the exact collision-free 63-bit level cache key
(`u, v < 2^30`, `ku == 0 ∧ kv < 4` or `kv == 0 ∧ ku < 4`). -/
@[inline] def lvlLeqCanCache (u v : LevelId) (ku kv : Nat) : Bool :=
  u32Lt u (0x40000000 : UInt32) && u32Lt v (0x40000000 : UInt32) &&
  ((Nat.beq ku 0 && Nat.blt kv 4) || (Nat.beq kv 0 && Nat.blt ku 4))

/-- Exact, collision-free `< 2^63` level-comparison cache key (`3-bit tag 0..6 | u[30b] | v[30b]`). -/
@[inline] def packLvlLeqKey (u v : LevelId) (ku kv : Nat) : UInt64 :=
  let tag : UInt8 :=
    if Nat.beq ku 0 then UInt8.ofNat kv
    else UInt8.ofNat (3 + ku)
  packTagPair30 tag u v

/-! Pure total semantic level comparison `u + ku ≤ v + kv`, memoized in `st.lvlLeqC`
(positive-only caching; zero `Int`, zero `Std.HashMap`). -/

/-- `0`-step `UnboxProd`/`SmallInline` barriers for `lvlLeqCore` so `IxCC`'s `UnboxProd`
never unboxes `WmState` on `lvlLeqCore` and bumps `arena`/`wm` refcounts via `needsMaterialize`. -/
def wmStateMkLvlIMax2Go (st : WmState) (u1 u2a u2b : LevelId) : Nat → WmState × LevelId × LevelId
  | 0 =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, ia) := ar0.mkLvlIMax u1 u2a ep
    let (a2, ib) := a1.mkLvlIMax u1 u2b ep
    (⟨a2, wm0, rwc0, dc0, ic0, ll0, ep, tl0, tc0, mrl0⟩, ia, ib)
  | n + 1 => wmStateMkLvlIMax2Go st u1 u2a u2b n

@[inline] def wmStateMkLvlIMax2 (st : WmState) (u1 u2a u2b : LevelId) : WmState × LevelId × LevelId :=
  wmStateMkLvlIMax2Go st u1 u2a u2b 0

def wmStateMkLvlIMax1Go (st : WmState) (u1 u2b : LevelId) : Nat → WmState × LevelId
  | 0 =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, ia) := ar0.mkLvlIMax u1 u2b ep
    (⟨a1, wm0, rwc0, dc0, ic0, ll0, ep, tl0, tc0, mrl0⟩, ia)
  | n + 1 => wmStateMkLvlIMax1Go st u1 u2b n

@[inline] def wmStateMkLvlIMax1 (st : WmState) (u1 u2b : LevelId) : WmState × LevelId :=
  wmStateMkLvlIMax1Go st u1 u2b 0

mutual

def lvlLeqSplitParam : Nat → WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool
  | 0, st, _, _, _, _, _ => (st, false)
  | fuel + 1, st, p, u, ku, v, kv =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, uz) := lvlSubstParamGo p (0 : UInt32) ep 64 ar0 u
    if isSentinel32 uz then (⟨a1, wm0, rwc0, dc0, ic0, ll0, ep, tl0, tc0, mrl0⟩, false)
    else
      let (a2, vz) := lvlSubstParamGo p (0 : UInt32) ep 64 a1 v
      if isSentinel32 vz then (⟨a2, wm0, rwc0, dc0, ic0, ll0, ep, tl0, tc0, mrl0⟩, false)
      else
        let (st1, okZ) := lvlLeqCore fuel ⟨a2, wm0, rwc0, dc0, ic0, ll0, ep, tl0, tc0, mrl0⟩ uz ku vz kv
        if !okZ then (st1, false)
        else
          let ar1 := st1.arena; let wm1 := st1.wm; let rwc1 := st1.rawWhnfC; let dc1 := st1.deltaC
          let ic1 := st1.instC; let ll1 := st1.lvlLeqC
          let ep1 := st1.curEpoch; let tl1 := st1.taskLimit; let tc1 := st1.taskCaps; let mrl1 := st1.maxReadLim
          let (a3, lp) := ar1.mkLvlParam p ep
          if isSentinel32 lp then (⟨a3, wm1, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩, false)
          else
            let (a4, lps) := a3.mkLvlSucc lp ep
            if isSentinel32 lps then (⟨a4, wm1, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩, false)
            else
              let (a5, us) := lvlSubstParamGo p lps ep 64 a4 u
              if isSentinel32 us then (⟨a5, wm1, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩, false)
              else
                let (a6, vs) := lvlSubstParamGo p lps ep 64 a5 v
                if isSentinel32 vs then (⟨a6, wm1, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩, false)
                else lvlLeqCore fuel ⟨a6, wm1, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩ us ku vs kv
termination_by structural fuel => fuel

def lvlLeqCore : Nat → WmState → LevelId → Nat → LevelId → Nat → WmState × Bool
  | 0, st, _, _, _, _ => (st, false)
  | fuel + 1, st, uIn, kuIn, vIn, kvIn =>
    let (u, du) := peelLvlSucc st.arena uIn
    let (v, dv) := peelLvlSucc st.arena vIn
    let ku0 := kuIn + du
    let kv0 := kvIn + dv
    let common := natMin ku0 kv0
    let ku := ku0 - common
    let kv := kv0 - common
    if u == v then (st, Nat.ble ku kv)
    else if st.arena.lvlTag u == ltagParam && st.arena.lvlTag v == ltagParam &&
        st.arena.lvlArg0 u == st.arena.lvlArg0 v then (st, Nat.ble ku kv)
    else if st.arena.lvlIsAlwaysZero u && Nat.ble ku kv then (st, true)
    else if st.arena.lvlIsAlwaysZero v && Nat.blt kv ku then (st, false)
    else
      let canCache := lvlLeqCanCache u v ku kv
      let key := packLvlLeqKey u v ku kv
      if canCache && st.lvlLeqC.getSessionRaw key st.curEpoch == acceptVerdict32 then
        (st, true)
      else
        let tu := st.arena.lvlTag u
        let tv := st.arena.lvlTag v
        let (stRes, ok) :=
          if tu == ltagMax then
            let u0 := st.arena.lvlArg0 u
            let u1 := st.arena.lvlArg1 u
            let (st1, ok1) := lvlLeqCore fuel st u0 ku v kv
            if !ok1 then (st1, false) else lvlLeqCore fuel st1 u1 ku v kv
          else if tu == ltagIMax then
            let u1 := st.arena.lvlArg0 u
            let u2 := st.arena.lvlArg1 u
            if st.arena.lvlIsAlwaysZero u2 then
              lvlLeqCore fuel st (0 : UInt32) ku v kv
            else if st.arena.lvlIsNeverZero u2 then
              let (st1, ok1) := lvlLeqCore fuel st u1 ku v kv
              if !ok1 then (st1, false) else lvlLeqCore fuel st1 u2 ku v kv
            else if st.arena.lvlTag u2 == ltagParam then
              let p := st.arena.lvlArg0 u2
              lvlLeqSplitParam fuel st p u ku v kv
            else if st.arena.lvlTag u2 == ltagMax then
              let u2a := st.arena.lvlArg0 u2
              let u2b := st.arena.lvlArg1 u2
              let (st2, ia, ib) := wmStateMkLvlIMax2 st u1 u2a u2b
              if isSentinel32 ia || isSentinel32 ib then (st2, false)
              else
                let (st1, ok1) := lvlLeqCore fuel st2 ia ku v kv
                if !ok1 then (st1, false) else lvlLeqCore fuel st1 ib ku v kv
            else if st.arena.lvlTag u2 == ltagIMax then
              let u2b := st.arena.lvlArg1 u2
              let (st2, ia) := wmStateMkLvlIMax1 st u1 u2b
              if isSentinel32 ia then (st2, false)
              else
                let (st1, ok1) := lvlLeqCore fuel st2 ia ku v kv
                if !ok1 then (st1, false) else lvlLeqCore fuel st1 u2 ku v kv
            else (st, false)
          else if tv == ltagMax then
            let v0 := st.arena.lvlArg0 v
            let v1 := st.arena.lvlArg1 v
            let (st1, ok1) := lvlLeqCore fuel st u ku v0 kv
            if ok1 then (st1, true)
            else
              let (st2, ok2) := lvlLeqCore fuel st1 u ku v1 kv
              if ok2 then (st2, true)
              else
                let p := findIMaxParam st2.arena 32 v
                if p == notFound32 then (st2, false)
                else lvlLeqSplitParam fuel st2 p u ku v kv
          else if tv == ltagIMax then
            let v1 := st.arena.lvlArg0 v
            let v2 := st.arena.lvlArg1 v
            if st.arena.lvlIsAlwaysZero v2 then
              lvlLeqCore fuel st u ku (0 : UInt32) kv
            else if st.arena.lvlIsNeverZero v2 then
              let (st1, ok1) := lvlLeqCore fuel st u ku v1 kv
              if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
            else if st.arena.lvlTag v2 == ltagParam then
              let p := st.arena.lvlArg0 v2
              lvlLeqSplitParam fuel st p u ku v kv
            else if st.arena.lvlTag v2 == ltagMax then
              let v2a := st.arena.lvlArg0 v2
              let v2b := st.arena.lvlArg1 v2
              let (st2, ia, ib) := wmStateMkLvlIMax2 st v1 v2a v2b
              if isSentinel32 ia || isSentinel32 ib then (st2, false)
              else
                let (st1, ok1) := lvlLeqCore fuel st2 u ku ia kv
                if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku ib kv
            else if st.arena.lvlTag v2 == ltagIMax then
              let v2b := st.arena.lvlArg1 v2
              let (st2, ia) := wmStateMkLvlIMax1 st v1 v2b
              if isSentinel32 ia then (st2, false)
              else
                let (st1, ok1) := lvlLeqCore fuel st2 u ku ia kv
                if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
            else (st, false)
          else (st, false)
        if ok then
          if canCache then
            (stRes.insertLvlLeqC key acceptVerdict32, true)
          else (stRes, true)
        else (stRes, false)
termination_by structural fuel => fuel

end

/-- Semantic equivalence of two universe levels (`u ≤ v ∧ v ≤ u`). -/
def lvlIsEquiv (st : WmState) (u v : LevelId) (fuel : Nat := 64) : WmState × Bool :=
  if u == v then (st, true)
  else
    let (st1, ok1) := lvlLeqCore fuel st u 0 v 0
    if !ok1 then (st1, false)
    else lvlLeqCore fuel st1 v 0 u 0

/-- Pointwise semantic equivalence of the level lists attached to two constant nodes `e1, e2`. -/
def constLvlsIsEquivLoop (e1 e2 : ExprId) (len : Nat) :
    Nat → Nat → WmState → WmState × Bool
  | 0, _, st => (st, true)
  | rem + 1, i, st =>
    if Nat.ble len i then (st, true)
    else
      let u1 := st.arena.exprConstLvlAt e1 i
      let u2 := st.arena.exprConstLvlAt e2 i
      let (st1, ok) := lvlIsEquiv st u1 u2 64
      if !ok then (st1, false) else constLvlsIsEquivLoop e1 e2 len rem (i + 1) st1

def constLvlsIsEquiv (st : WmState) (e1 e2 : ExprId) : WmState × Bool :=
  let n1 := st.arena.exprConstLvlCount e1
  let n2 := st.arena.exprConstLvlCount e2
  if !Nat.beq n1 n2 then (st, false)
  else constLvlsIsEquivLoop e1 e2 n1 n1 0 st

/-- Push all universe levels of constant node `constExpr` onto `wm.lvlBuf`, returning `(lvlBase, lvlLen)`. -/
def pushConstLvlsLoop (a : ConIxArena) (constExpr : ExprId) (n : Nat) :
    Nat → Nat → WmArea → WmArea × Bool
  | 0, _, wm => (wm, true)
  | rem + 1, i, wm =>
    if Nat.ble n i then (wm, true)
    else
      let (wm1, ok) := wm.pushLvl (a.exprConstLvlAt constExpr i)
      if !ok then (wm1, false) else pushConstLvlsLoop a constExpr n rem (i + 1) wm1

/-- Instantiate a `pwCode8` under `wm.lvlBuf[lvlBase .. lvlBase + lvlLen)`. -/
def pwCodeSubstFromBuf (a : ConIxArena) (wm : WmArea) (lvlBase lvlLen pwCode : UInt32) : UInt32 :=
  if pwCode == pwCodeNever then pwCodeNever
  else if pwCode == pwCodeAlways then pwCodeAlways
  else if !pwCodeValid pwCode then pwCode
  else if u32Lt pwCode pwCodeTwoBase then
    let p := pwCode - pwCodeOneBase
    if u32Lt p lvlLen then a.lvlZeronessPwCode (wm.lvlAt (lvlBase + p))
    else pwCode
  else
    let (p, q) := decodePair16 (pwCode - pwCodeTwoBase)
    let cp := if u32Lt p lvlLen then a.lvlZeronessPwCode (wm.lvlAt (lvlBase + p)) else pwCodeOfOne p
    let cq := if u32Lt q lvlLen then a.lvlZeronessPwCode (wm.lvlAt (lvlBase + q)) else pwCodeOfOne q
    pwCodeInter cp cq

/-- Instantiate universe level parameters in expression `e` using `wm.lvlBuf[lvlBase .. lvlBase + lvlLen)`.
O(1) no-op whenever `lvlLen == 0 || !infoHasLP (a.exprInfo e)` (single `exprInfo` read per node!). -/
def exprInstLvlsArrLoop (wm : WmArea) (lvlBase lvlLen epoch : UInt32) (e : ExprId) (n : Nat) :
    Nat → Nat → ConIxArena → Array LevelId → ConIxArena × Array LevelId × Bool
  | 0, _, a, acc => (a, acc, true)
  | rem + 1, i, a, acc =>
    if Nat.ble n i then (a, acc, true)
    else
      let (a1, u') := lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i)
      if isSentinel32 u' then (a1, acc, false)
      else exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n rem (i + 1) a1 (acc.push u')

@[inline] def substMemoFinish (canMemo : Bool) (mkey : UInt64) (ar : ConIxArena) (res : ExprId) :
    ConIxArena × ExprId :=
  if canMemo && !isSentinel32 res then (ar.substMemoPut mkey res, res) else (ar, res)

/-- Directly recursive epoch-memoized worker for `exprInstLevels` (`O(DAG)` on shared DAGs;
`isRoot = true` advances `substEpoch` once on compound entry and skips redundant root lookup/store). -/
def exprInstLevelsCore (wm : WmArea) (lvlBase lvlLen epoch : UInt32) :
    Bool → Nat → ConIxArena → ExprId → ConIxArena × ExprId
  | _, 0, a, _ => (a, fallbackSentinel32)
  | isRoot, fuel + 1, a, e =>
    if isRoot && lvlLen == (0 : UInt32) then (a, e)
    else
      let inf := a.exprInfo e
      if !infoHasLP inf then (a, e)
      else
        let t := infoTag inf
        let a0 := a.exprArg0 e
        let a1 := a.exprArg1 e
        if t == etagSort then
          let (ar1, u') := lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a a0
          if isSentinel32 u' then (ar1, u') else ar1.mkSort u' epoch
        else if t == etagConst1 then
          let (ar1, u') := lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a a1
          if isSentinel32 u' then (ar1, u') else ar1.mkConst1 a0 u' epoch
        else if t == etagConst then
          let n := a.exprConstLvlCount e
          let (ar1, us', ok) := exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n n 0 a (emptyU32 n)
          if !ok then (ar1, fallbackSentinel32) else ar1.mkConst a0 us' epoch
        else if t != etagFVar && t != etagApp && t != etagLam &&
                t != etagForallE && t != etagLetE && t != etagProj then
          (a, e)
        else
          let aCur := if isRoot then a.beginSubstMemo else a
          let canMemo := !isRoot
          let mkey := packPair30 e (0 : UInt32)
          let hit := if canMemo then aCur.substMemoGet mkey else notFound32
          if hit != notFound32 then (aCur, hit)
          else if t == etagFVar then
            let isPrf := infoIsProofFast inf
            let (ar1, ty') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur a1
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, id) := ar1.mkFVar a0 ty' epoch isPrf
              substMemoFinish canMemo mkey ar2 id
          else if t == etagApp then
            let (ar1, f') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur a0
            if isSentinel32 f' then (ar1, f')
            else
              let (ar2, x') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 a1
              if isSentinel32 x' then (ar2, x')
              else
                let (ar3, id) := ar2.mkApp f' x' epoch
                substMemoFinish canMemo mkey ar3 id
          else if t == etagLam then
            let pw := infoPwCode inf
            let (ar1, ty') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, b') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 a1
              if isSentinel32 b' then (ar2, b')
              else
                let pw' := pwCodeSubstFromBuf ar2 wm lvlBase lvlLen pw
                if !pwCodeValid pw' then (ar2, fallbackSentinel32)
                else
                  let (ar3, id) := ar2.mkLam ty' b' pw' epoch
                  substMemoFinish canMemo mkey ar3 id
          else if t == etagForallE then
            let pw := infoPwCode inf
            let (ar1, ty') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, b') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 a1
              if isSentinel32 b' then (ar2, b')
              else
                let pw' := pwCodeSubstFromBuf ar2 wm lvlBase lvlLen pw
                if !pwCodeValid pw' then (ar2, fallbackSentinel32)
                else
                  let (ar3, id) := ar2.mkForallE ty' b' pw' epoch
                  substMemoFinish canMemo mkey ar3 id
          else if t == etagLetE then
            let v0 := aCur.extra0At a1
            let b0 := aCur.extra1At a1
            let (ar1, ty') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, v') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 v0
              if isSentinel32 v' then (ar2, v')
              else
                let (ar3, b') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar2 b0
                if isSentinel32 b' then (ar3, b')
                else
                  let (ar4, id) := ar3.mkLetE ty' v' b' epoch
                  substMemoFinish canMemo mkey ar4 id
          else
            let fIdx := aCur.extra0At a1
            let sub := aCur.extra1At a1
            let (ar1, sub') := exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur sub
            if isSentinel32 sub' then (ar1, sub')
            else
              let (ar2, id) := ar1.mkProj a0 fIdx sub' epoch
              substMemoFinish canMemo mkey ar2 id

@[inline] def exprInstLevels (wm : WmArea) (lvlBase lvlLen epoch : UInt32)
    (fuel : Nat) (a : ConIxArena) (e : ExprId) : ConIxArena × ExprId :=
  exprInstLevelsCore wm lvlBase lvlLen epoch true fuel a e

/-- Session-memoized universe instantiation `(constExpr, rawExpr) ↦ instExpr` in `st.instC`
(`reqLim = 0`, `reqCaps = 0` — pure syntactic substitution, invariant across all tasks!). -/
def wmInstLevelsCached (st : WmState) (constExpr rawExpr : ExprId) (nLvls instFuel : Nat) :
    WmState × ExprId :=
  if Nat.beq nLvls 0 || !st.arena.exprHasLP rawExpr then (st, rawExpr)
  else
    let key := packPair30 constExpr rawExpr
    let hit := st.instC.getSessionRaw key st.curEpoch
    if hit != notFound32 then (st, hit)
    else
      let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
      let ic0 := st.instC; let ll0 := st.lvlLeqC
      let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
      let lvlBase := wm0.lvlSp
      let (wm1, okL) := pushConstLvlsLoop ar0 constExpr nLvls nLvls 0 wm0
      if !okL then (⟨ar0, wm1.setLvlSp lvlBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, fallbackSentinel32)
      else
        let (a1, res) := exprInstLevels wm1 lvlBase (UInt32.ofNat nLvls) ep0 instFuel ar0 rawExpr
        let wm2 := wm1.setLvlSp lvlBase
        if isSentinel32 res then (⟨a1, wm2, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, res)
        else
          let ic1 := ic0.insertSession key res ep0
          (⟨a1, wm2, rwc0, dc0, ic1, ll0, ep0, tl0, tc0, mrl0⟩, res)

/-! ## Fused Parallel `BVar` Instantiation (`wmInstEnv`, `wmInst1`) & `wmAbstract1` -/

/-- Directly recursive epoch-memoized worker for `wmInstEnv` (`O(DAG)` on shared DAGs). -/
def wmInstEnvCore (wm : WmArea) (envBase envLen epoch : UInt32) :
    Bool → Nat → ConIxArena → UInt32 → ExprId → ConIxArena × ExprId
  | _, 0, a, _, _ => (a, fallbackSentinel32)
  | isRoot, fuel + 1, a, depth, e =>
    if isRoot && envLen == (0 : UInt32) then (a, e)
    else
      let inf := a.exprInfo e
      let bvb := infoBVarBound inf
      if bvb != bvarSat16 && u32Le bvb depth then (a, e)
      else
        let t := infoTag inf
        let a0 := a.exprArg0 e
        let a1 := a.exprArg1 e
        if t == etagBVar then
          if u32Lt a0 depth then (a, e)
          else
            let rel := a0 - depth
            if u32Lt rel envLen then
              let rep := wm.envAt (envBase + envLen - (1 : UInt32) - rel)
              (a, rep)
            else
              a.mkBVar (a0 - envLen) epoch
        else if t != etagApp && t != etagLam && t != etagForallE &&
                t != etagLetE && t != etagProj then
          (a, e)
        else
          let aCur := if isRoot then a.beginSubstMemo else a
          let canMemo := !isRoot && u32Lt depth (0x40000000 : UInt32)
          let mkey := packPair30 e depth
          let hit := if canMemo then aCur.substMemoGet mkey else notFound32
          if hit != notFound32 then (aCur, hit)
          else if t == etagApp then
            let (ar1, f') := wmInstEnvCore wm envBase envLen epoch false fuel aCur depth a0
            if isSentinel32 f' then (ar1, f')
            else
              let (ar2, x') := wmInstEnvCore wm envBase envLen epoch false fuel ar1 depth a1
              if isSentinel32 x' then (ar2, x')
              else if f' == a0 && x' == a1 then substMemoFinish canMemo mkey ar2 e
              else
                let (ar3, id) := ar2.mkApp f' x' epoch
                substMemoFinish canMemo mkey ar3 id
          else if t == etagLam then
            let pw := infoPwCode inf
            let (ar1, ty') := wmInstEnvCore wm envBase envLen epoch false fuel aCur depth a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, b') := wmInstEnvCore wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) a1
              if isSentinel32 b' then (ar2, b')
              else if ty' == a0 && b' == a1 then substMemoFinish canMemo mkey ar2 e
              else
                let (ar3, id) := ar2.mkLam ty' b' pw epoch
                substMemoFinish canMemo mkey ar3 id
          else if t == etagForallE then
            let pw := infoPwCode inf
            let (ar1, ty') := wmInstEnvCore wm envBase envLen epoch false fuel aCur depth a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, b') := wmInstEnvCore wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) a1
              if isSentinel32 b' then (ar2, b')
              else if ty' == a0 && b' == a1 then substMemoFinish canMemo mkey ar2 e
              else
                let (ar3, id) := ar2.mkForallE ty' b' pw epoch
                substMemoFinish canMemo mkey ar3 id
          else if t == etagLetE then
            let v0 := aCur.extra0At a1
            let b0 := aCur.extra1At a1
            let (ar1, ty') := wmInstEnvCore wm envBase envLen epoch false fuel aCur depth a0
            if isSentinel32 ty' then (ar1, ty')
            else
              let (ar2, v') := wmInstEnvCore wm envBase envLen epoch false fuel ar1 depth v0
              if isSentinel32 v' then (ar2, v')
              else
                let (ar3, b') := wmInstEnvCore wm envBase envLen epoch false fuel ar2 (depth + (1 : UInt32)) b0
                if isSentinel32 b' then (ar3, b')
                else if ty' == a0 && v' == v0 && b' == b0 then substMemoFinish canMemo mkey ar3 e
                else
                  let (ar4, id) := ar3.mkLetE ty' v' b' epoch
                  substMemoFinish canMemo mkey ar4 id
          else
            let fIdx := aCur.extra0At a1
            let sub := aCur.extra1At a1
            let (ar1, sub') := wmInstEnvCore wm envBase envLen epoch false fuel aCur depth sub
            if isSentinel32 sub' then (ar1, sub')
            else if sub' == sub then substMemoFinish canMemo mkey ar1 e
            else
              let (ar2, id) := ar1.mkProj a0 fIdx sub' epoch
              substMemoFinish canMemo mkey ar2 id

/-- Fused parallel `bvar` substitution replacing `bvar (depth + k)` (`k < envLen`)
with `wm.envExprs[envBase + envLen - 1 - k]` (all replacement terms are `bvar`-closed,
matching `IxCK.Kernel.Expr.instantiateList`!).
Single `exprInfo` read per node (`bvarBound16 ≤ depth` subsumes `bvarBound == 0` closed skip!)
with zero-allocation epoch-stamped DAG memoization via `a.scratchExprs.substMemo`. -/
@[inline] def wmInstEnv (wm : WmArea) (envBase envLen epoch : UInt32)
    (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) : ConIxArena × ExprId :=
  wmInstEnvCore wm envBase envLen epoch true fuel a depth e

/-- Single-argument instantiation `body.instantiate1 arg` with `O(1)` `BVarMask` skips
(checks `exprMaskClosed`, `bvar 0` direct hit, and closedness of `arg`). -/
def wmInst1 (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32) :
    ConIxArena × WmArea × ExprId :=
  if a.isClosedExact body then (a, wm, body)
  else if a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32) then (a, wm, arg)
  else if !a.isClosedExact arg then (a, wm, fallbackSentinel32)
  else
    let envBase := wm.envSp
    let (wm1, ok) := wm.pushEnv arg
    if !ok then (a, wm1, fallbackSentinel32)
    else
      let (a1, res) := wmInstEnv wm1 envBase (1 : UInt32) epoch fuel a (0 : UInt32) body
      (a1, wm1.setEnvSp envBase, res)

/-- Directly recursive epoch-memoized worker for `wmAbstract1` (`O(DAG)` on shared DAGs). -/
def wmAbstract1Core (targetFVarId epoch : UInt32) :
    Bool → Nat → ConIxArena → UInt32 → ExprId → ConIxArena × ExprId
  | _, 0, a, _, _ => (a, fallbackSentinel32)
  | isRoot, fuel + 1, a, depth, e =>
    let inf := a.exprInfo e
    if !infoHasFVar inf then (a, e)
    else
      let t := infoTag inf
      let a0 := a.exprArg0 e
      let a1 := a.exprArg1 e
      if t == etagFVar then
        if a0 == targetFVarId then a.mkBVar depth epoch else (a, e)
      else if t != etagApp && t != etagLam && t != etagForallE &&
              t != etagLetE && t != etagProj then
        (a, e)
      else
        let aCur := if isRoot then a.beginSubstMemo else a
        let canMemo := !isRoot && u32Lt depth (0x40000000 : UInt32)
        let mkey := packPair30 e depth
        let hit := if canMemo then aCur.substMemoGet mkey else notFound32
        if hit != notFound32 then (aCur, hit)
        else if t == etagApp then
          let (ar1, f') := wmAbstract1Core targetFVarId epoch false fuel aCur depth a0
          if isSentinel32 f' then (ar1, f')
          else
            let (ar2, x') := wmAbstract1Core targetFVarId epoch false fuel ar1 depth a1
            if isSentinel32 x' then (ar2, x')
            else if f' == a0 && x' == a1 then substMemoFinish canMemo mkey ar2 e
            else
              let (ar3, id) := ar2.mkApp f' x' epoch
              substMemoFinish canMemo mkey ar3 id
        else if t == etagLam then
          let pw := infoPwCode inf
          let (ar1, ty') := wmAbstract1Core targetFVarId epoch false fuel aCur depth a0
          if isSentinel32 ty' then (ar1, ty')
          else
            let (ar2, b') := wmAbstract1Core targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) a1
            if isSentinel32 b' then (ar2, b')
            else if ty' == a0 && b' == a1 then substMemoFinish canMemo mkey ar2 e
            else
              let (ar3, id) := ar2.mkLam ty' b' pw epoch
              substMemoFinish canMemo mkey ar3 id
        else if t == etagForallE then
          let pw := infoPwCode inf
          let (ar1, ty') := wmAbstract1Core targetFVarId epoch false fuel aCur depth a0
          if isSentinel32 ty' then (ar1, ty')
          else
            let (ar2, b') := wmAbstract1Core targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) a1
            if isSentinel32 b' then (ar2, b')
            else if ty' == a0 && b' == a1 then substMemoFinish canMemo mkey ar2 e
            else
              let (ar3, id) := ar2.mkForallE ty' b' pw epoch
              substMemoFinish canMemo mkey ar3 id
        else if t == etagLetE then
          let v0 := aCur.extra0At a1
          let b0 := aCur.extra1At a1
          let (ar1, ty') := wmAbstract1Core targetFVarId epoch false fuel aCur depth a0
          if isSentinel32 ty' then (ar1, ty')
          else
            let (ar2, v') := wmAbstract1Core targetFVarId epoch false fuel ar1 depth v0
            if isSentinel32 v' then (ar2, v')
            else
              let (ar3, b') := wmAbstract1Core targetFVarId epoch false fuel ar2 (depth + (1 : UInt32)) b0
              if isSentinel32 b' then (ar3, b')
              else if ty' == a0 && v' == v0 && b' == b0 then substMemoFinish canMemo mkey ar3 e
              else
                let (ar4, id) := ar3.mkLetE ty' v' b' epoch
                substMemoFinish canMemo mkey ar4 id
        else
          let fIdx := aCur.extra0At a1
          let sub := aCur.extra1At a1
          let (ar1, sub') := wmAbstract1Core targetFVarId epoch false fuel aCur depth sub
          if isSentinel32 sub' then (ar1, sub')
          else if sub' == sub then substMemoFinish canMemo mkey ar1 e
          else
            let (ar2, id) := ar1.mkProj a0 fIdx sub' epoch
            substMemoFinish canMemo mkey ar2 id

/-- Abstract `fvar targetFVarId` to `bvar depth` inside `e` (`O(1)` skip if `!infoHasFVar`,
single `exprInfo` read per node, zero-allocation epoch-stamped DAG memoization). -/
@[inline] def wmAbstract1 (targetFVarId epoch : UInt32)
    (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) : ConIxArena × ExprId :=
  wmAbstract1Core targetFVarId epoch true fuel a depth e

/-! ## Spine Helpers on `WmArea.argStack` -/

/-- Unwind an application spine `f a_0 ... a_{k-1}` onto `wm.argStack` (top = `a_0`),
returning `(wm', headExpr, ok)`. -/
def unwindAppToStackLoop (a : ConIxArena) : Nat → WmArea → ExprId → WmArea × ExprId × Bool
  | 0, wm, e => (wm, e, false)
  | fuel + 1, wm, e =>
    if a.exprTag e == etagApp then
      let (wm1, ok) := wm.pushArg (a.exprArg1 e)
      if !ok then (wm1, e, false)
      else unwindAppToStackLoop a fuel wm1 (a.exprArg0 e)
    else (wm, e, true)

/-- Rebuild `mkAppN head` by popping all arguments down to `argBase` from `wm.argStack`. -/
def rebuildArgsLoop (argBase epoch : UInt32) :
    Nat → ConIxArena → WmArea → ExprId → ConIxArena × WmArea × ExprId
  | 0, a, wm, _ => (a, wm.setArgSp argBase, fallbackSentinel32)
  | fuel + 1, a, wm, acc =>
    if u32Le wm.argSp argBase then (a, wm, acc)
    else
      let (wm1, arg) := wm.popArg
      let (a1, acc1) := a.mkApp acc arg epoch
      if isSentinel32 acc1 then (a1, wm1.setArgSp argBase, acc1)
      else rebuildArgsLoop argBase epoch fuel a1 wm1 acc1

/-- Check whether the first `n` syntactic `∀` binders of `ty` all carry `pwCode == pwCodeNever`
(licensing `Certs.skip` for every slot without invoking `Infer .io`/`DefEq`!). -/
def telescopeSlotsAllNever (a : ConIxArena) : Nat → ExprId → Bool
  | 0, _ => true
  | n + 1, ty =>
    if a.exprTag ty == etagForallE && a.exprPwCode ty == pwCodeNever then
      telescopeSlotsAllNever a n (a.exprArg1 ty)
    else false

/-! ## First-Order Machine Step Result (`WmStepRes`) -/

/-- First-order result of `wmRunStep` (zero closures; cleanly separates `IxCK.Rules.Red`
direct transitions from certified `Fast.lean` callbacks). -/
inductive WmStepRes where
  | done (expr : ExprId)
  | needBeta (ty body arg : ExprId) (argBase projBase : UInt32)
  | needProjCert (ctorTy : ExprId) (ctorArgBase ctorArgCount : UInt32)
                 (fieldVal : ExprId) (outerArgBase outerProjBase : UInt32)
  | needIotaCert (recTy ctorTy : ExprId)
                 (recArgBase majorIdx rulePrefix : UInt32)
                 (majorArgBase ctorParams nfields : UInt32)
                 (majPrep rhsApp : ExprId) (needParamsEq needIdxEq : Bool)
                 (outerArgBase outerProjBase : UInt32)
  | needIotaMajorWhnf (recHead majorRaw : ExprId)
                      (recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32)
  | fallback
  deriving Inhabited

/-! ## Individual 1-to-1 `IxCK.Rules.Red` Transition Primitives -/

/-- **`wmBeta` (`Red.betaGate` / `Red.beta`):**
Reduces `(λ (x : ty), body) arg` when `pwCode == pwCodeNever` (skipping unused `arg`
in `O(1)` via `BVarMask`!), or signals `.needBeta` when certification is required. -/
def wmBeta (st : WmState) (lamId arg argBase projBase : UInt32) (instFuel : Nat := 1024) :
    WmState × WmStepRes :=
  let ty := st.arena.exprArg0 lamId
  let body := st.arena.exprArg1 lamId
  if st.arena.exprPwCode lamId == pwCodeNever then
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, wm1, red) := wmInst1 instFuel ar0 wm0 body arg ep0
    if isSentinel32 red then (⟨a1, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else (⟨a1, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done red)
  else
    (st, .needBeta ty body arg argBase projBase)

/-- `0`-step `UnboxProd`/`SmallInline` barrier for `wmBetaPeelLoop`: pops top `argStack`
and pushes `arg` onto `envExprs` strictly linearly (`rc = 0`, zero `WmArea` COW copies!). -/
def wmAreaPopArgPushEnvGo (w : WmArea) (top arg : UInt32) : Nat → WmArea × Bool
  | 0 =>
    if u32Le w.envCap w.envSp then
      let aS := w.argStack; let aC := w.argCap
      let eS := w.envExprs; let eSp := w.envSp; let eC := w.envCap
      let pSt := w.projStruct; let pFd := w.projField; let pMk := w.projArgMark
      let pSp := w.projSp; let pC := w.projCap
      let lB := w.lvlBuf; let lSp := w.lvlSp; let lC := w.lvlCap
      (⟨aS, top, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩, false)
    else
      let idx := w.envSp.toNat
      let aS := w.argStack; let aC := w.argCap
      let eS := w.envExprs; let eSp := w.envSp; let eC := w.envCap
      let pSt := w.projStruct; let pFd := w.projField; let pMk := w.projArgMark
      let pSp := w.projSp; let pC := w.projCap
      let lB := w.lvlBuf; let lSp := w.lvlSp; let lC := w.lvlCap
      (⟨aS, top, aC,
        eS.setIfInBounds idx (arg ||| (0 : UInt32)), eSp + (1 : UInt32), eC,
        pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩, true)
  | n + 1 => wmAreaPopArgPushEnvGo w top arg n

@[inline] def wmAreaPopArgPushEnv (w : WmArea) (top arg : UInt32) : WmArea × Bool :=
  wmAreaPopArgPushEnvGo w top arg 0

/-- Peel up to `rem` consecutive `pwCode == pwCodeNever` `etagLam` binders whose
corresponding arguments on `wm.argStack` (above `argBase`) are `bvar`-closed
(`exprMaskClosed`), popping them from `wm.argStack` and pushing onto `wm.envExprs`
(outermost `arg_0` at `envBase`, innermost `arg_{k-1}` at `envBase + k - 1`).
Strictly linear (`rc = 1` on `wm`). -/
def wmBetaPeelLoop (a : ConIxArena) (argBase : UInt32) :
    Nat → WmArea → ExprId → UInt32 → WmArea × ExprId × UInt32
  | 0, wm, cur, cnt => (wm, cur, cnt)
  | rem + 1, wm, cur, cnt =>
    if a.exprTag cur == etagLam && a.exprPwCode cur == pwCodeNever &&
       u32Lt argBase wm.argSp && u32Lt wm.envSp wm.envCap then
      let top := wm.argSp - (1 : UInt32)
      let arg := wm.argAt top
      if !a.isClosedExact arg then (wm, cur, cnt)
      else
        let (wm1, ok) := wmAreaPopArgPushEnv wm top arg
        if !ok then (wm1, cur, cnt)
        else wmBetaPeelLoop a argBase rem wm1 (a.exprArg1 cur) (cnt + (1 : UInt32))
    else (wm, cur, cnt)

/-- Fused multi-arg **`wmBetaSpine` (`Red.betaGate` × k or `Red.beta` `.needBeta`)**:
Peels all consecutive `pwCode == pwCodeNever` `etagLam` binders matching available
`argStack` arguments in a single L2 pass and performs ONE fused `wmInstEnv` (with `O(1)`
closed-body and direct `bvar` selector skips), avoiding `O(k² · |body|)` intermediate
lambda allocations! -/
def wmBetaSpine (st : WmState) (lamId argBase projBase : UInt32) (instFuel : Nat := 1024) :
    WmState × WmStepRes :=
  if st.arena.exprPwCode lamId != pwCodeNever then
    let (wm1, arg) := st.wm.popArg
    ({ st with wm := wm1 }, .needBeta (st.arena.exprArg0 lamId) (st.arena.exprArg1 lamId) arg argBase projBase)
  else
    let ar0 := st.arena; let wm0 := st.wm; let wc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let envBase := wm0.envSp
    let (wm1, body, cnt) := wmBetaPeelLoop ar0 argBase 64 wm0 lamId (0 : UInt32)
    if cnt == (0 : UInt32) then
      (⟨ar0, wm1.setEnvSp envBase, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else if ar0.isClosedExact body then
      (⟨ar0, wm1.setEnvSp envBase, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done body)
    else if ar0.exprTag body == etagBVar && u32Lt (ar0.exprArg0 body) cnt then
      let rep := wm1.envAt (envBase + cnt - (1 : UInt32) - ar0.exprArg0 body)
      (⟨ar0, wm1.setEnvSp envBase, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done rep)
    else
      let (a1, red) := wmInstEnv wm1 envBase cnt ep0 instFuel ar0 (0 : UInt32) body
      let wm2 := wm1.setEnvSp envBase
      if isSentinel32 red then (⟨a1, wm2, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
      else (⟨a1, wm2, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done red)

/-- **`wmZeta` (`letE` substitution — gated on `allowZeta`):**
When `allowZeta = false` (annotated `IxCK.Rules.Red` mode), fails closed with `.fallback`;
when `allowZeta = true`, instantiates `body` with `val` using `BVarMask` skips. -/
def wmZeta (st : WmState) (letId : ExprId) (allowZeta : Bool) (instFuel : Nat := 1024) :
    WmState × WmStepRes :=
  if !allowZeta then (st, .fallback)
  else
    let ex := st.arena.exprArg1 letId
    let val := st.arena.extra0At ex
    let body := st.arena.extra1At ex
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, wm1, red) := wmInst1 instFuel ar0 wm0 body val ep0
    if isSentinel32 red then (⟨a1, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else (⟨a1, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done red)

/-- Post-`noteReadLim` continuation of `wmDeltaMiss` (zero-overhead proof hook). -/
@[inline] def wmDeltaAfterNote (st1 : WmState) (constExpr valId declReq : ExprId) (nLvls instFuel : Nat) :
    WmState × ExprId :=
  if Nat.beq nLvls 0 || !st1.arena.exprHasLP valId then (st1, valId)
  else
    let ar0 := st1.arena; let wm0 := st1.wm; let rwc0 := st1.rawWhnfC; let dc0 := st1.deltaC
    let ic0 := st1.instC; let ll0 := st1.lvlLeqC
    let ep0 := st1.curEpoch; let tl0 := st1.taskLimit; let tc0 := st1.taskCaps; let mrl0 := st1.maxReadLim
    let lvlBase := wm0.lvlSp
    let (wm1, ok) := pushConstLvlsLoop ar0 constExpr nLvls nLvls 0 wm0
    if !ok then (⟨ar0, wm1.setLvlSp lvlBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, fallbackSentinel32)
    else
      let (a1, unfolded) :=
        exprInstLevels wm1 lvlBase (UInt32.ofNat nLvls) ep0 instFuel ar0 valId
      let wm2 := wm1.setLvlSp lvlBase
      if isSentinel32 unfolded then
        (⟨a1, wm2, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, unfolded)
      else
        let dc1 := dc0.insert constExpr unfolded declReq (0 : UInt32) ep0
        (⟨a1, wm2, rwc0, dc1, ic0, ll0, ep0, tl0, tc0, mrl0⟩, unfolded)

/-- Cache-miss worker of `wmDelta` (`Red.delta`), inserting level-instantiated
polymorphic definition bodies into `st.deltaC` (`reqCaps = 0`). -/
def wmDeltaMiss (st : WmState) (constExpr : ExprId) (instFuel : Nat := 1024) :
    WmState × ExprId :=
  let cid := st.arena.exprArg0 constExpr
  let cs := st.arena.env.consts
  if !cs.isVisibleAt cid st.taskLimit then (st, notFound32)
  else
    let m0 := cs.meta0At cid
    if cmetaKind m0 != ckindDefn || !cmetaCanUnfold m0 then (st, notFound32)
    else
      let valId := cs.valAt cid
      if valId == nullHandle then (st, notFound32)
      else
        let nLvls := st.arena.exprConstLvlCount constExpr
        if !Nat.beq nLvls (cmetaNumLvls m0).toNat then (st, notFound32)
        else
          let declReq := cs.declLimitAt cid + (1 : UInt32)
          wmDeltaAfterNote (st.noteReadLim declReq) constExpr valId declReq nLvls instFuel

/-- **`wmDelta` (`Red.delta`):**
Unfolds one `ckindDefn` constant head `constExpr` strictly respecting
`declLimit < taskLimit`, `canUnfold = true`, `valOrOff != nullHandle`, and
`|us| == numLvls`. Records `maxReadLim := max maxReadLim (declLimit + 1)`.
Memoizes universe-polymorphic `constExpr -> instVal` in `st.deltaC` (`reqCaps = 0`) so
both `wmRunLoop` (`doDelta = true`) and `unfoldHeadOnce` share one warm cache!
Theorems, opaques, and axioms NEVER unfold! -/
def wmDelta (st : WmState) (constExpr : ExprId) (instFuel : Nat := 1024) :
    WmState × ExprId :=
  if st.arena.exprTag constExpr != etagConst0 then
    let hit := st.deltaC.getHit constExpr st.curEpoch st.taskLimit (0 : UInt32)
    if hit.isHit then (st.noteReadLim hit.reqLim, hit.val)
    else wmDeltaMiss st constExpr instFuel
  else
    wmDeltaMiss st constExpr instFuel

/-- Read a literal `Nat` value from a WHNF'd expression (`etagNatImm`, `etagNatBig`, or `Nat.zero`). -/
@[inline] def wmRawNatLit? (a : ConIxArena) (e : ExprId) : Option Nat :=
  let t := a.exprTag e
  if isNatTag t then some (a.exprNatVal e)
  else if t == etagConst0 && a.exprArg0 e == cidNatZero then some 0
  else none

/-- Check `IxCK.Kernel.Rules.natAddTyOk` on `cidNatAdd` directly on `WmState`
(level-monomorphic unfoldable `ckindDefn` of type `Nat → Nat → Nat`, `pwCodeNever`). -/
@[inline] def isNatAddTyOkWm (st : WmState) : Bool :=
  let cs := st.arena.env.consts
  if !cs.isVisibleAt cidNatAdd st.taskLimit then false
  else
    let m0 := cs.meta0At cidNatAdd
    if cmetaKind m0 != ckindDefn || !cmetaCanUnfold m0 ||
        cs.valAt cidNatAdd == nullHandle || cmetaNumLvls m0 != (0 : UInt32) then false
    else
      let ty := cs.typeIdAt cidNatAdd
      if ty == nullHandle || st.arena.exprTag ty != etagForallE || st.arena.exprPwCode ty != pwCodeNever then false
      else
        let d1 := st.arena.exprArg0 ty
        let b1 := st.arena.exprArg1 ty
        if st.arena.exprTag d1 != etagConst0 || st.arena.exprArg0 d1 != cidNat ||
            st.arena.exprTag b1 != etagForallE then false
        else
          let d2 := st.arena.exprArg0 b1
          let c := st.arena.exprArg1 b1
          st.arena.exprTag d2 == etagConst0 && st.arena.exprArg0 d2 == cidNat &&
          st.arena.exprTag c == etagConst0 && st.arena.exprArg0 c == cidNat

/-- **`wmNatLitToCtor` (`Red.natLit`, `Red.natAddSucc`, `Red.natAddZero`):**
Expand one layer of a `Nat` literal (`0 ↦ Nat.zero`, `k+1 ↦ Nat.succ k`) or a `Nat.add`
offset major (`Nat.add b (k+1) ↦ Nat.succ (natAddLit b k)`, `Nat.add b 0 ↦ b`)
strictly gated on `capsHasNat taskCaps` (and `isNatAddTyOkWm` for `Nat.add`)! -/
def wmNatLitToCtor (st : WmState) (e : ExprId) : WmState × ExprId :=
  if !capsHasNat st.taskCaps then (st, e)
  else if isNatTag (st.arena.exprTag e) then
    let n := st.arena.exprNatVal e
    let st1 := st.noteReadLim (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
    match n with
    | 0 => st1.withMkConst0 cidNatZero
    | k + 1 =>
      let ar0 := st1.arena; let wm0 := st1.wm; let rwc0 := st1.rawWhnfC; let dc0 := st1.deltaC
      let ic0 := st1.instC; let ll0 := st1.lvlLeqC
      let ep0 := st1.curEpoch; let tl0 := st1.taskLimit; let tc0 := st1.taskCaps; let mrl0 := st1.maxReadLim
      let (a1, sHead) := ar0.mkConst0 cidNatSucc ep0
      if isSentinel32 sHead then (⟨a1, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, sHead)
      else
        let (a2, litK) := a1.mkNatLit k ep0
        if isSentinel32 litK then (⟨a2, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, litK)
        else
          let (a3, res) := a2.mkApp sHead litK ep0
          (⟨a3, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, res)
  else if st.arena.exprTag e == etagApp && isNatAddTyOkWm st then
    let fn := st.arena.exprArg0 e
    let rhs := st.arena.exprArg1 e
    if st.arena.exprTag fn == etagApp &&
        isConstTag (st.arena.exprTag (st.arena.exprArg0 fn)) &&
        st.arena.exprArg0 (st.arena.exprArg0 fn) == cidNatAdd then
      let lhs := st.arena.exprArg1 fn
      let st1 := st.noteReadLim
        (u32Max (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
                (st.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)))
      match wmRawNatLit? st1.arena rhs with
      | some 0 => (st1, lhs)
      | some (k + 1) =>
        if isNatTag (st1.arena.exprTag rhs) then
          let ar0 := st1.arena; let wm0 := st1.wm; let rwc0 := st1.rawWhnfC; let dc0 := st1.deltaC
          let ic0 := st1.instC; let ll0 := st1.lvlLeqC
          let ep0 := st1.curEpoch; let tl0 := st1.taskLimit; let tc0 := st1.taskCaps; let mrl0 := st1.maxReadLim
          let (a1, sHead) := ar0.mkConst0 cidNatSucc ep0
          if isSentinel32 sHead then (⟨a1, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, sHead)
          else if Nat.beq k 0 then
            let (a2, res) := a1.mkApp sHead lhs ep0
            (⟨a2, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, res)
          else
            let (a2, addHead) := a1.mkConst0 cidNatAdd ep0
            if isSentinel32 addHead then (⟨a2, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, addHead)
            else
              let (a3, addLhs) := a2.mkApp addHead lhs ep0
              if isSentinel32 addLhs then (⟨a3, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, addLhs)
              else
                let (a4, litK) := a3.mkNatLit k ep0
                if isSentinel32 litK then (⟨a4, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, litK)
                else
                  let (a5, inner) := a4.mkApp addLhs litK ep0
                  if isSentinel32 inner then (⟨a5, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, inner)
                  else
                    let (a6, res) := a5.mkApp sHead inner ep0
                    (⟨a6, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, res)
        else (st, e)
      | none => (st, e)
    else (st, e)
  else (st, e)

/-- DoS-guarded `Nat` op evaluator matching `IxCK.Kernel.natOpResultExec` (`2^24` guard
on `Nat.pow` and `Nat.shiftLeft`, arbitrary precision via `--nat-cells`). -/
def wmNatOpEval (st : WmState) (cid : ConstId) (n1 n2 : Nat) : WmState × ExprId :=
  if cid == cidNatPred then st.withMkNatLit (n1 - 1)
  else if cid == cidNatAdd then st.withMkNatLit (n1 + n2)
  else if cid == cidNatSub then st.withMkNatLit (n1 - n2)
  else if cid == cidNatMul then st.withMkNatLit (n1 * n2)
  else if cid == cidNatPow then
    if Nat.blt 16777216 n2 || (Nat.blt 2 n1 && Nat.blt 1 n2 && Nat.blt 0 (Nat.shiftRight n1 (16777216 / n2))) then
      (st, notFound32)
    else st.withMkNatLit (n1 ^ n2)
  else if cid == cidNatDiv then st.withMkNatLit (n1 / n2)
  else if cid == cidNatMod then st.withMkNatLit (n1 % n2)
  else if cid == cidNatGcd then st.withMkNatLit (Nat.gcd n1 n2)
  else if cid == cidNatLand then st.withMkNatLit (Nat.land n1 n2)
  else if cid == cidNatLor then st.withMkNatLit (Nat.lor n1 n2)
  else if cid == cidNatXor then st.withMkNatLit (Nat.xor n1 n2)
  else if cid == cidNatShiftLeft then
    if Nat.blt 16777216 n2 then (st, notFound32)
    else st.withMkNatLit (Nat.shiftLeft n1 n2)
  else if cid == cidNatShiftRight then st.withMkNatLit (Nat.shiftRight n1 n2)
  else if cid == cidNatBeq then
    let resCid := if Nat.beq n1 n2 then cidBoolTrue else cidBoolFalse
    st.withMkConst0 resCid
  else if cid == cidNatBle then
    let resCid := if Nat.ble n1 n2 then cidBoolTrue else cidBoolFalse
    st.withMkConst0 resCid
  else (st, notFound32)

/-- Find a `RecRuleSoA` index matching `ctorCid` inside `[start .. start + count)`. -/
def findRecRuleLoop (rr : RecRuleSoA) (ctorCid : ConstId) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, idx =>
    if ((rr.ctorCid.getD idx (0 : UInt32)) ||| (0 : UInt32)) == ctorCid then UInt32.ofNat idx
    else findRecRuleLoop rr ctorCid rem (idx + 1)

/-- Push `count` items from `wm.argStack` in spine order (`top - 0, top - 1, ...`) onto `wm.envExprs`
or rebuild `mkAppN` directly from an `argStack` slice `[top - 1, top - 2, ..., top - count]`. -/
def applyStackSliceLoop (wm : WmArea) (topIdx : UInt32) (epoch : UInt32) :
    Nat → Nat → ConIxArena → ExprId → ConIxArena × ExprId
  | 0, _, a, acc => (a, acc)
  | rem + 1, k, a, acc =>
    let arg := wm.argAt (topIdx - UInt32.ofNat k)
    let (a1, acc1) := a.mkApp acc arg epoch
    if isSentinel32 acc1 then (a1, acc1)
    else applyStackSliceLoop wm topIdx epoch rem (k + 1) a1 acc1

/-- Post-`noteReadLim` core of `wmProj` (fuel-parametric proof hook; zero runtime overhead). -/
@[inline] def wmProjAfterNote (fLvl fInst : Nat) : WmState → ConstSoA → ProjTableSoA →
    Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    WmState × WmStepRes
  | ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, cs, pt, ti, fieldIdx, ctorCid,
      numParams, numLvls, ctorArgBase, cHead, cArity, outerArgBase, outerProjBase =>
    -- Check `FireSem`: if `structSort` is `Prop`, guard level at `us` must be `AlwaysZero`!
    let structSort := (pt.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)
    let lvlBase := wm0.lvlSp
    let (wm2, okLvls) := pushConstLvlsLoop ar0 cHead numLvls.toNat numLvls.toNat 0 wm0
    if !okLvls then (⟨ar0, (wm2.setLvlSp lvlBase).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else
      let (a1, fireOk) :=
        if !ar0.lvlIsAlwaysZero structSort then (ar0, true)
        else
          let gIdx := ((pt.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
          let guardLvl := (pt.guards.getD gIdx (0 : UInt32)) ||| (0 : UInt32)
          let (aG, instG) := lvlInstFromBufGo wm2 lvlBase numLvls ep0 fLvl ar0 guardLvl
          if isSentinel32 instG then (aG, false)
          else (aG, aG.lvlIsAlwaysZero instG)
      if !fireOk then
        (⟨a1, (wm2.setLvlSp lvlBase).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done nullHandle)
      else
        -- Extract `args[numParams + fieldIdx]` (top of ctorArg stack = arg 0!)
        let fieldPos := numParams + fieldIdx
        let fieldVal := wm2.argAt (wm2.argSp - (1 : UInt32) - fieldPos)
        let rawCtorTy := cs.typeIdAt ctorCid
        if telescopeSlotsAllNever a1 cArity.toNat rawCtorTy then
          -- Ultra-fast path: `pwCodeNever` is invariant under universe instantiation,
          -- so `Certs.skip` discharges every slot with ZERO `exprInstLevels` allocation!
          (⟨a1, (wm2.setLvlSp lvlBase).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done fieldVal)
        else
          let st2a : WmState := ⟨a1, wm2.setLvlSp lvlBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
          let (st2, ctorTyInst) := wmInstLevelsCached st2a cHead rawCtorTy numLvls.toNat fInst
          if isSentinel32 ctorTyInst then
            ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .fallback)
          else if telescopeSlotsAllNever st2.arena cArity.toNat ctorTyInst then
            -- Fast path: `Certs.skip` discharges every slot with ZERO inference!
            ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .done fieldVal)
          else
            -- Certified path: keep `ctorArgs` on stack for `Fast.lean`'s `checkCertsKhm`!
            (st2,
             .needProjCert ctorTyInst ctorArgBase cArity fieldVal outerArgBase outerProjBase)

/-- Fuel-parametric core of `wmProj` (`Red.projArg` + `Red.proj`). -/
def wmProjCore (fUnw fLvl fInst : Nat) (st : WmState)
    (structCid fieldIdx subWhnf outerArgBase outerProjBase : UInt32) : WmState × WmStepRes :=
  let cs := st.arena.env.consts
  if !cs.isVisibleAt structCid st.taskLimit then (st, .done nullHandle)
  else
    let tblIdx := cs.aux1At structCid
    if tblIdx == (0 : UInt32) || !Nat.blt tblIdx.toNat st.arena.env.projTbls.structCid.size then
      (st, .done nullHandle)
    else
      let pt := st.arena.env.projTbls
      let ti := tblIdx.toNat
      let numFields := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
      if !u32Lt fieldIdx numFields then (st, .done nullHandle)
      else
        let ctorCid := (pt.ctorCid.getD ti (0 : UInt32)) ||| (0 : UInt32)
        let numParams := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
        let numLvls := (pt.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)
        let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
        let ic0 := st.instC; let ll0 := st.lvlLeqC
        let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
        let ctorArgBase := wm0.argSp
        let (wm1, cHead, okUnw) := unwindAppToStackLoop ar0 fUnw wm0 subWhnf
        if !okUnw then (⟨ar0, wm1.setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
        else
          let cArity := wm1.argSp - ctorArgBase
          let ht := ar0.exprTag cHead
          if !isConstTag ht || ar0.exprArg0 cHead != ctorCid ||
              cArity != numParams + numFields ||
              !Nat.beq (ar0.exprConstLvlCount cHead) numLvls.toNat ||
              !cs.isVisibleAt ctorCid tl0 then
            (⟨ar0, wm1.setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done nullHandle)
          else
            let st1 := (⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ : WmState).noteReadLim
              (u32Max (cs.declLimitAt structCid + (1 : UInt32)) (cs.declLimitAt ctorCid + (1 : UInt32)))
            wmProjAfterNote fLvl fInst st1 cs pt ti fieldIdx ctorCid numParams numLvls
              ctorArgBase cHead cArity outerArgBase outerProjBase

/-- **`wmProj` (`Red.projArg` + `Red.proj`):**
Attempts structural projection `proj_{structCid, fieldIdx} subWhnf`.
Returns:
* `.done fieldVal` if `FireSem` holds and all constructor binder slots are `.never` (`Certs.skip`),
* `.needProjCert ...` if `FireSem` holds and a non-`.never` slot requires `Fast.lean` certification,
* `.done nullHandle` (sentinel meaning stuck — caller rebuilds `.proj structCid fieldIdx subWhnf`),
* `.fallback` on capacity/fuel error. -/
@[inline] def wmProj (st : WmState) (structCid fieldIdx subWhnf outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  wmProjCore 1024 64 512 st structCid fieldIdx subWhnf outerArgBase outerProjBase

/-- Check pointwise semantic equivalence of constructor levels `cHead[0..ctorNumLvls)`
against recursor levels `recHead[lvlOff..lvlOff + ctorNumLvls)` (`wmIota` helper). -/
def wmIotaCheckLvls (cHead recHead : ExprId) (ctorNumLvls lvlOff : Nat) :
    Nat → Nat → WmState → WmState × Bool
  | 0, _, s => (s, true)
  | rem + 1, i, s =>
    if Nat.ble ctorNumLvls i then (s, true)
    else
      let uC := s.arena.exprConstLvlAt cHead i
      let uR := s.arena.exprConstLvlAt recHead (lvlOff + i)
      let (s1, ok) := lvlIsEquiv s uC uR 64
      if !ok then (s1, false) else wmIotaCheckLvls cHead recHead ctorNumLvls lvlOff rem (i + 1) s1

/-- Post-`ctorTy` continuation of `wmIota` (zero-overhead proof hook). -/
@[inline] def wmIotaAfterCtorTy (st4 : WmState)
    (rhsInst recTyInst ctorTyInst majPrep majorIdx rulePrefix needArgs
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  let a3 := st4.arena; let wm5 := st4.wm; let rwc0 := st4.rawWhnfC; let dc0 := st4.deltaC
  let ic0 := st4.instC; let ll0 := st4.lvlLeqC
  let ep0 := st4.curEpoch; let tl0 := st4.taskLimit; let tc0 := st4.taskCaps; let mrl0 := st4.maxReadLim
  let (a4, rhsWithPrefix) :=
    applyStackSliceLoop wm5 recTop ep0 rulePrefix.toNat 0 a3 rhsInst
  if isSentinel32 rhsWithPrefix then
    (⟨a4, wm5.setArgSp majArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
  else
    let (a5, rhsApp) :=
      applyStackSliceLoop wm5 (wm5.argSp - (1 : UInt32) - ctorParams) ep0 nfields.toNat 0 a4 rhsWithPrefix
    if isSentinel32 rhsApp then
      (⟨a5, wm5.setArgSp majArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else
      let needParamsEq := (rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)
      let needIdxEq := majorIdx != rulePrefix
      let allSkip :=
        !needParamsEq && !needIdxEq &&
        telescopeSlotsAllNever a5 needArgs.toNat recTyInst &&
        telescopeSlotsAllNever a5 majArity.toNat ctorTyInst
      if allSkip then
        let wmDone := wm5.setArgSp (majArgBase - needArgs)
        (⟨a5, wmDone, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done rhsApp)
      else
        (⟨a5, wm5, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩,
         .needIotaCert recTyInst ctorTyInst
           (majArgBase - needArgs) majorIdx rulePrefix
           majArgBase ctorParams nfields
           majPrep rhsApp needParamsEq needIdxEq
           outerArgBase outerProjBase)

/-- Peel `rem` consecutive `pwCode == pwCodeNever` `etagLam` binders (for fused ι→β). -/
def peelNeverLamsLoop (a : ConIxArena) : Nat → ExprId → ExprId × Bool
  | 0, cur => (cur, true)
  | rem + 1, cur =>
    if a.exprTag cur == etagLam && a.exprPwCode cur == pwCodeNever then
      peelNeverLamsLoop a rem (a.exprArg1 cur)
    else (cur, false)

/-- Push `rem` `bvar`-closed args from `wm.argStack[topIdx - k]` onto `wm.envExprs` (for fused ι→β). -/
def pushClosedStackSliceLoop (a : ConIxArena) (topIdx : UInt32) :
    Nat → Nat → WmArea → WmArea × Bool
  | 0, _, wm => (wm, true)
  | rem + 1, k, wm =>
    let arg := wm.argAt (topIdx - UInt32.ofNat k)
    if !a.isClosedExact arg then (wm, false)
    else
      let (wm1, ok) := wm.pushEnv arg
      if !ok then (wm1, false)
      else pushClosedStackSliceLoop a topIdx rem (k + 1) wm1

/-- Post-`recTy` continuation of `wmIota` (zero-overhead proof hook). -/
@[inline] def wmIotaAfterRec (fInst : Nat) (st5 : WmState) (cs : ConstSoA)
    (cHead rhsInst recTyInst majPrep ctorCid majorIdx rulePrefix needArgs ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  let (st6, ctorTyInst) := wmInstLevelsCached st5 cHead (cs.typeIdAt ctorCid) ctorNumLvls.toNat fInst
  if isSentinel32 ctorTyInst then
    ({ st6 with wm := st6.wm.setArgSp majArgBase }, .fallback)
  else
    wmIotaAfterCtorTy st6 rhsInst recTyInst ctorTyInst majPrep
      majorIdx rulePrefix needArgs recTop majArgBase majArity ctorParams nfields rFlags
      outerArgBase outerProjBase

/-- Post-constructor-visibility continuation of `wmIota` (fuel-parametric proof hook; zero runtime overhead). -/
@[inline] def wmIotaAfterCtor (fInst : Nat) (st3 : WmState) (cs : ConstSoA)
    (recHead cHead majPrep recCid ctorCid majorIdx rulePrefix needArgs numLvls ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags rhsRaw outerArgBase outerProjBase : UInt32)
    (lvlOff : Nat) : WmState × WmStepRes :=
  let (st4, lvlsOk) := wmIotaCheckLvls cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3
  if !lvlsOk then
    ({ st4 with wm := st4.wm.setArgSp majArgBase }, .done nullHandle)
  else
    let (st5, rhsInst) := wmInstLevelsCached st4 recHead rhsRaw numLvls.toNat fInst
    if isSentinel32 rhsInst then
      ({ st5 with wm := st5.wm.setArgSp majArgBase }, .fallback)
    else
      let needParamsEq := (rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)
      let needIdxEq := majorIdx != rulePrefix
      if !needParamsEq && !needIdxEq &&
          telescopeSlotsAllNever st5.arena needArgs.toNat (cs.typeIdAt recCid) &&
          telescopeSlotsAllNever st5.arena majArity.toNat (cs.typeIdAt ctorCid) then
        -- Ultra-fast path: fuse ι-reduction directly into multi-arg β-reduction
        -- when `rhsInst` starts with `rulePrefix + nfields` `pwCodeNever` lambdas!
        let totalArgs := rulePrefix + nfields
        let ar5 := st5.arena; let wm5 := st5.wm; let rwc5 := st5.rawWhnfC; let dc5 := st5.deltaC
        let ic5 := st5.instC; let ll5 := st5.lvlLeqC
        let ep5 := st5.curEpoch; let tl5 := st5.taskLimit; let tc5 := st5.taskCaps; let mrl5 := st5.maxReadLim
        let (innerBody, canFuse) := peelNeverLamsLoop ar5 totalArgs.toNat rhsInst
        if canFuse && totalArgs != (0 : UInt32) then
          let envBase := wm5.envSp
          let majFieldTop := wm5.argSp - (1 : UInt32) - ctorParams
          let (wmP1, ok1) := pushClosedStackSliceLoop ar5 recTop rulePrefix.toNat 0 wm5
          let (wmP2, ok2) :=
            if ok1 then pushClosedStackSliceLoop ar5 majFieldTop nfields.toNat 0 wmP1
            else (wmP1, false)
          if ok2 then
            if ar5.isClosedExact innerBody then
              (⟨ar5, (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs), rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .done innerBody)
            else if ar5.exprTag innerBody == etagBVar && u32Lt (ar5.exprArg0 innerBody) totalArgs then
              let rep := wmP2.envAt (envBase + totalArgs - (1 : UInt32) - ar5.exprArg0 innerBody)
              (⟨ar5, (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs), rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .done rep)
            else
              let (aRed, red) := wmInstEnv wmP2 envBase totalArgs ep5 fInst ar5 (0 : UInt32) innerBody
              if isSentinel32 red then
                (⟨aRed, (wmP2.setEnvSp envBase).setArgSp majArgBase, rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .fallback)
              else
                (⟨aRed, (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs), rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .done red)
          else
            let wm3 := wmP2.setEnvSp envBase
            let (a4, rhsWithPrefix) :=
              applyStackSliceLoop wm3 recTop ep5 rulePrefix.toNat 0 ar5 rhsInst
            if isSentinel32 rhsWithPrefix then
              (⟨a4, wm3.setArgSp majArgBase, rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .fallback)
            else
              let (a5, rhsApp) :=
                applyStackSliceLoop wm3 (wm3.argSp - (1 : UInt32) - ctorParams) ep5 nfields.toNat 0 a4 rhsWithPrefix
              if isSentinel32 rhsApp then
                (⟨a5, wm3.setArgSp majArgBase, rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .fallback)
              else
                (⟨a5, wm3.setArgSp (majArgBase - needArgs), rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .done rhsApp)
        else
          let (a4, rhsWithPrefix) :=
            applyStackSliceLoop wm5 recTop ep5 rulePrefix.toNat 0 ar5 rhsInst
          if isSentinel32 rhsWithPrefix then
            (⟨a4, wm5.setArgSp majArgBase, rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .fallback)
          else
            let (a5, rhsApp) :=
              applyStackSliceLoop wm5 (wm5.argSp - (1 : UInt32) - ctorParams) ep5 nfields.toNat 0 a4 rhsWithPrefix
            if isSentinel32 rhsApp then
              (⟨a5, wm5.setArgSp majArgBase, rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .fallback)
            else
              (⟨a5, wm5.setArgSp (majArgBase - needArgs), rwc5, dc5, ic5, ll5, ep5, tl5, tc5, mrl5⟩, .done rhsApp)
      else
        let (st6, recTyInst) := wmInstLevelsCached st5 recHead (cs.typeIdAt recCid) numLvls.toNat fInst
        if isSentinel32 recTyInst then
          ({ st6 with wm := st6.wm.setArgSp majArgBase }, .fallback)
        else
          wmIotaAfterRec fInst st6 cs cHead rhsInst recTyInst majPrep
            ctorCid majorIdx rulePrefix needArgs ctorNumLvls recTop majArgBase majArity
            ctorParams nfields rFlags outerArgBase outerProjBase

/-- Post-major-WHNF continuation of `wmIota` (non-recursive fuel-parametric proof hook). -/
def wmIotaAfterMajor (fUnw fInst : Nat) (st1 : WmState) (cs : ConstSoA)
    (recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  let (st2, majPrep) := wmNatLitToCtor st1 majW
  if isSentinel32 majPrep then (st2, .fallback)
  else
    let ar2 := st2.arena; let wm2 := st2.wm; let rwc2 := st2.rawWhnfC; let dc2 := st2.deltaC
    let ic2 := st2.instC; let ll2 := st2.lvlLeqC
    let ep2 := st2.curEpoch; let tl2 := st2.taskLimit; let tc2 := st2.taskCaps; let mrl2 := st2.maxReadLim
    let majArgBase := wm2.argSp
    let (wm1, cHead, okUnw) := unwindAppToStackLoop ar2 fUnw wm2 majPrep
    if !okUnw then (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .fallback)
    else
      let majArity := wm1.argSp - majArgBase
      let ht := ar2.exprTag cHead
      if !isConstTag ht then
        (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .done nullHandle)
      else
        let ctorCid := ar2.exprArg0 cHead
        let rulesSlice := cs.aux1At recCid
        let rStart := recRulesStart rulesSlice
        let rCount := recRulesCount rulesSlice
        let ruleIdx := findRecRuleLoop ar2.env.recRules ctorCid rCount rStart
        if ruleIdx == notFound32 || !cs.isVisibleAt ctorCid tl2 then
          (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .done nullHandle)
        else
          let rr := ar2.env.recRules
          let ri := ruleIdx.toNat
          let rFlags := (rr.flags.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let ctorParams := (rr.ctorParams.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let nfields := (rr.nfields.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let rhsRaw := (rr.rhs.getD ri nullHandle) ||| (0 : UInt32)
          if (rFlags &&& rflagInert) != (0 : UInt32) || (rFlags &&& rflagPlain) == (0 : UInt32) then
            (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .fallback)
          else if majArity != ctorParams + nfields then
            (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .done nullHandle)
          else
            let ctorMeta := cs.meta0At ctorCid
            let ctorNumLvls := cmetaNumLvls ctorMeta
            if !Nat.beq (ar2.exprConstLvlCount cHead) ctorNumLvls.toNat ||
                u32Lt numLvls ctorNumLvls then
              (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .done nullHandle)
            else
              let lvlOff := numLvls.toNat - ctorNumLvls.toNat
              if !Nat.ble lvlOff 1 then
                (⟨ar2, wm1.setArgSp majArgBase, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩, .fallback)
              else
                let st3 := (⟨ar2, wm1, rwc2, dc2, ic2, ll2, ep2, tl2, tc2, mrl2⟩ : WmState).noteReadLim
                  (cs.declLimitAt ctorCid + (1 : UInt32))
                wmIotaAfterCtor fInst st3 cs recHead cHead majPrep recCid ctorCid majorIdx rulePrefix
                  needArgs numLvls ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags rhsRaw
                  outerArgBase outerProjBase lvlOff

/-- Walk an application spine to its head without mutating `WmArea`. -/
def unwindHeadOnlyLoop (a : ConIxArena) : Nat → ExprId → ExprId
  | 0, e => e
  | fuel + 1, e =>
    if a.exprTag e == etagApp then unwindHeadOnlyLoop a fuel (a.exprArg0 e)
    else e

/-- O(1) check whether a recursor major premise is ALREADY a `Nat` literal or constructor app
(skipping `wmRunLoop` + `wmFinishStuck` + `rebuildArgsLoop` double-unwind on 90% of `wmIota`!). -/
@[inline] def isMajorAlreadyCtor (a : ConIxArena) (e : ExprId) : Bool :=
  let t := a.exprTag e
  if isNatTag t then true
  else if isConstTag t then
    cmetaKind (a.env.consts.meta0At (a.exprArg0 e)) == ckindCtor
  else if t == etagApp then
    let h := unwindHeadOnlyLoop a 256 e
    isConstTag (a.exprTag h) && cmetaKind (a.env.consts.meta0At (a.exprArg0 h)) == ckindCtor
  else false

/-- Commit a `wmRunLoop true true` argument reduction into `st1.rawWhnfC` and merge `maxReadLim`,
or restore `(aSp0, pSp0)` and return `notFound32` if `r` did not reach `.done`. -/
def wmNatRunFinish (st1 : WmState) (arg : ExprId) (r : WmStepRes)
    (aSp0 pSp0 savedLim : UInt32) : WmState × ExprId :=
  match r with
  | .done w0 =>
    let subReq := st1.maxReadLim
    (st1.insertRawWhnfC arg w0 subReq savedLim, w0)
  | _ =>
    ({ st1 with
       wm := (st1.wm.setArgSp aSp0).setProjSp pSp0
       maxReadLim := u32Max savedLim st1.maxReadLim }, notFound32)

/-! ## Main Krivine Head Machine (`wmRunStep` + `wmIota` + `wmNatLit` + `wmRun`) -/

/-- `0`-step `UnboxProd`/`SmallInline` barriers for `wmRunLoop` and `wmFinishStuck` so `IxCC`'s
`UnboxProd` never unboxes `WmState` and triggers `needsMaterialize` refcount bumps on `arena`/`wm`. -/
def wmStatePushArgGo (st : WmState) (arg : ExprId) : Nat → WmState × Bool
  | 0 =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (wm1, ok) := wm0.pushArg arg
    (⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, ok)
  | n + 1 => wmStatePushArgGo st arg n

@[inline] def wmStatePushArg (st : WmState) (arg : ExprId) : WmState × Bool :=
  wmStatePushArgGo st arg 0

def wmStatePushProjGo (st : WmState) (structCid fieldEncoded argBase : UInt32) : Nat → WmState × Bool
  | 0 =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (wm1, ok) := wm0.pushProj structCid fieldEncoded argBase
    (⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, ok)
  | n + 1 => wmStatePushProjGo st structCid fieldEncoded argBase n

@[inline] def wmStatePushProj (st : WmState) (structCid fieldEncoded argBase : UInt32) : WmState × Bool :=
  wmStatePushProjGo st structCid fieldEncoded argBase 0

def wmStateMkProjGo (st : WmState) (pStruct pField rebuilt : UInt32) : Nat → WmState × ExprId
  | 0 =>
    let arP := st.arena; let wmP := st.wm; let rwcP := st.rawWhnfC; let dcP := st.deltaC
    let icP := st.instC; let llP := st.lvlLeqC
    let epP := st.curEpoch; let tlP := st.taskLimit; let tcP := st.taskCaps; let mrlP := st.maxReadLim
    let (a2, stuckProj) := arP.mkProj pStruct pField rebuilt epP
    (⟨a2, wmP, rwcP, dcP, icP, llP, epP, tlP, tcP, mrlP⟩, stuckProj)
  | n + 1 => wmStateMkProjGo st pStruct pField rebuilt n

@[inline] def wmStateMkProj (st : WmState) (pStruct pField rebuilt : UInt32) : WmState × ExprId :=
  wmStateMkProjGo st pStruct pField rebuilt 0

mutual

/-- **`wmNatLit` (`Red.natSucc`, `Red.natPred`, `Red.natOp`):**
Checks whether `headExpr` (with `nArgs` pending arguments at the top of `wm.argStack`)
is an enabled `Nat` operation on literal-reducing arguments, returning `(st', resExpr)`
(`notFound32` if stuck / not applicable, `fallbackSentinel32` on cap/fuel hit). -/
def wmNatLit (fuel : Nat) (st : WmState) (headExpr : ExprId) (nArgs : UInt32) :
    WmState × ExprId :=
  match fuel with
  | 0 => (st, fallbackSentinel32)
  | fuel' + 1 =>
    if st.arena.exprTag headExpr != etagConst0 then (st, notFound32)
    else
      let cid := st.arena.exprArg0 headExpr
      let aSp0 := st.wm.argSp
      let pSp0 := st.wm.projSp
      if cid == cidNatSucc && u32Le (1 : UInt32) nArgs && capsHasNat st.taskCaps then
        let arg0 := st.wm.argAt (aSp0 - (1 : UInt32))
        if st.arena.exprHasFVar arg0 then (st, notFound32)
        else
        let p1 :=
          match wmRawNatLit? st.arena arg0 with
          | some _ => (st, arg0)
          | none =>
            let wHit := st.rawWhnfC.getHit arg0 st.curEpoch st.taskLimit st.taskCaps
            if wHit.isHit then (st.noteReadLim wHit.reqLim, wHit.val)
            else
              let savedLim := st.maxReadLim
              let (stR, r0) := wmRunLoop fuel' true true { st with maxReadLim := (0 : UInt32) } arg0 aSp0 pSp0
              wmNatRunFinish stR arg0 r0 aSp0 pSp0 savedLim
        let st1 := p1.1
        let w0 := p1.2
        if w0 == notFound32 then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n =>
            let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
            let (st3, res) := st2.withMkNatLit (n + 1)
            if isSentinel32 res then (st3, fallbackSentinel32)
            else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
          | none => (st1, notFound32)
      else
        let opIdx := natOpIdxOfCid cid
        if opIdx == notFound32 || !capsHasNatOp st.taskCaps opIdx then (st, notFound32)
        else if !st.arena.env.consts.isVisibleAt cid st.taskLimit then (st, notFound32)
        else if cid == cidNatPred && u32Le (1 : UInt32) nArgs then
          let arg0 := st.wm.argAt (aSp0 - (1 : UInt32))
          if st.arena.exprHasFVar arg0 then (st, notFound32)
          else
          let p1 :=
            match wmRawNatLit? st.arena arg0 with
            | some _ => (st, arg0)
            | none =>
              let wHit := st.rawWhnfC.getHit arg0 st.curEpoch st.taskLimit st.taskCaps
              if wHit.isHit then (st.noteReadLim wHit.reqLim, wHit.val)
              else
                let savedLim := st.maxReadLim
                let (stR, r0) := wmRunLoop fuel' true true { st with maxReadLim := (0 : UInt32) } arg0 aSp0 pSp0
                wmNatRunFinish stR arg0 r0 aSp0 pSp0 savedLim
          let st1 := p1.1
          let w0 := p1.2
          if w0 == notFound32 then (st1, notFound32)
          else
            match wmRawNatLit? st1.arena w0 with
            | some n =>
              let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cid + (1 : UInt32))
              let (st3, res) := wmNatOpEval st2 cid n 0
              if res == notFound32 || isSentinel32 res then (st3, res)
              else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
            | none => (st1, notFound32)
        else if cid != cidNatPred && u32Le (2 : UInt32) nArgs then
          let arg0 := st.wm.argAt (aSp0 - (1 : UInt32))
          let arg1 := st.wm.argAt (aSp0 - (2 : UInt32))
          if st.arena.exprHasFVar arg0 || st.arena.exprHasFVar arg1 then (st, notFound32)
          else
          let p1 :=
            match wmRawNatLit? st.arena arg0 with
            | some _ => (st, arg0)
            | none =>
              let wHit := st.rawWhnfC.getHit arg0 st.curEpoch st.taskLimit st.taskCaps
              if wHit.isHit then (st.noteReadLim wHit.reqLim, wHit.val)
              else
                let savedLim := st.maxReadLim
                let (stR, r0) := wmRunLoop fuel' true true { st with maxReadLim := (0 : UInt32) } arg0 aSp0 pSp0
                wmNatRunFinish stR arg0 r0 aSp0 pSp0 savedLim
          let st1 := p1.1
          let w0 := p1.2
          if w0 == notFound32 then (st1, notFound32)
          else
            match wmRawNatLit? st1.arena w0 with
            | some n1 =>
              let p2 :=
                match wmRawNatLit? st1.arena arg1 with
                | some _ => (st1, arg1)
                | none =>
                  let wHit := st1.rawWhnfC.getHit arg1 st1.curEpoch st1.taskLimit st1.taskCaps
                  if wHit.isHit then (st1.noteReadLim wHit.reqLim, wHit.val)
                  else
                    let savedLim := st1.maxReadLim
                    let (stR, r1) := wmRunLoop fuel' true true { st1 with maxReadLim := (0 : UInt32) } arg1 aSp0 pSp0
                    wmNatRunFinish stR arg1 r1 aSp0 pSp0 savedLim
              let st2 := p2.1
              let w1 := p2.2
              if w1 == notFound32 then (st2, notFound32)
              else
                match wmRawNatLit? st2.arena w1 with
                | some n2 =>
                  let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt cid + (1 : UInt32))
                  let (st4, res) := wmNatOpEval st3 cid n1 n2
                  if res == notFound32 || isSentinel32 res then (st4, res)
                  else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
                | none => (st2, notFound32)
            | none => (st1, notFound32)
        else (st, notFound32)
termination_by structural fuel

/-- **`wmIota` (`Red.iota`):**
Attempts recursor ι-reduction on `recHead` applied to `nArgs ≥ majorIdx + 1` arguments
at the top of `wm.argStack`.
Returns:
* `.done rhsApp` if `.plain`, `slotsNever`, `paramsBlind`, and `majorIdx == rulePrefix` (fast path!),
* `.needIotaCert ...` if certified telescope / parameter / index checks are needed by `Fast.lean`,
* `.done nullHandle` if major is stuck (not a firing constructor),
* `.fallback` on capacity/fuel/nested/rescue boundary. -/
def wmIota (fuel : Nat) (st : WmState) (recHead : ExprId) (nArgs outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  match fuel with
  | 0 => (st, .fallback)
  | fuel' + 1 =>
    let recCid := st.arena.exprArg0 recHead
    let cs := st.arena.env.consts
    if !cs.isVisibleAt recCid st.taskLimit then (st, .done nullHandle)
    else
      let m0 := cs.meta0At recCid
      if cmetaKind m0 != ckindRec then (st, .done nullHandle)
      else
        let aux0 := cs.aux0At recCid
        let majorIdx := hi16 aux0
        let rulePrefix := lo16 aux0
        let needArgs := majorIdx + (1 : UInt32)
        let numLvls := cmetaNumLvls m0
        if u32Lt nArgs needArgs || !Nat.beq (st.arena.exprConstLvlCount recHead) numLvls.toNat then
          (st, .done nullHandle)
        else
          let st0 := st.noteReadLim (cs.declLimitAt recCid + (1 : UInt32))
          -- Top of `argStack` = `arg 0`, so `arg[majorIdx]` sits at `argSp - 1 - majorIdx`
          let recTop := st0.wm.argSp - (1 : UInt32)
          let majorRaw := st0.wm.argAt (recTop - majorIdx)
          -- Prepare major premise: O(1) ctor/lit bypass -> `rawWhnfC` cache hit -> `wmRunLoop` + cache insert!
          if isMajorAlreadyCtor st0.arena majorRaw then
            wmIotaAfterMajor 1024 512 st0 cs recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop
              outerArgBase outerProjBase
          else
            let wHit := st0.rawWhnfC.getHit majorRaw st0.curEpoch st0.taskLimit st0.taskCaps
            if wHit.isHit then
              wmIotaAfterMajor 1024 512 (st0.noteReadLim wHit.reqLim) cs recHead wHit.val recCid
                majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase
            else
              let savedLim := st0.maxReadLim
              let aSp0 := st0.wm.argSp
              let pSp0 := st0.wm.projSp
              let (st1, rMaj) := wmRunLoop fuel' true true { st0 with maxReadLim := (0 : UInt32) }
                majorRaw aSp0 pSp0
              match rMaj with
              | .done majW =>
                let subReq := st1.maxReadLim
                let st1c := st1.insertRawWhnfC majorRaw majW subReq savedLim
                wmIotaAfterMajor 1024 512 st1c cs recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop
                  outerArgBase outerProjBase
              | .fallback =>
                ({ st1 with
                   wm := (st1.wm.setArgSp aSp0).setProjSp pSp0
                   maxReadLim := u32Max savedLim st1.maxReadLim }, .fallback)
              | _ =>
                ({ st1 with
                   wm := (st1.wm.setArgSp aSp0).setProjSp pSp0
                   maxReadLim := u32Max savedLim st1.maxReadLim },
                 .needIotaMajorWhnf recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop
                   outerArgBase outerProjBase)
termination_by structural fuel

/-- Unwind stuck head `cur`: rebuilds pending arguments in `[argBase .. wm.argSp)` onto
`cur`, then pops any pending `.proj` continuations (`wmProj` → resume `wmRunLoop` on hit,
or rebuild stuck `.proj` and continue unwinding outer frames on miss — never re-looping!). -/
def wmFinishStuck (fuel : Nat) (allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) : WmState × WmStepRes :=
  match fuel with
  | 0 => ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
  | fuel' + 1 =>
    let ar0 := st.arena; let wm0 := st.wm; let rwc0 := st.rawWhnfC; let dc0 := st.deltaC
    let ic0 := st.instC; let ll0 := st.lvlLeqC
    let ep0 := st.curEpoch; let tl0 := st.taskLimit; let tc0 := st.taskCaps; let mrl0 := st.maxReadLim
    let (a1, wm1, rebuilt) := rebuildArgsLoop argBase ep0 1024 ar0 wm0 cur
    if isSentinel32 rebuilt then
      (⟨a1, (wm1.setArgSp argBase).setProjSp projBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else if u32Lt projBase wm1.projSp then
      let topP := wm1.projSp - (1 : UInt32)
      let pStruct := (wm1.projStruct.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pFieldRaw := (wm1.projField.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let outerDoDelta := (pFieldRaw &&& (0x80000000 : UInt32)) != (0 : UInt32)
      let pField := pFieldRaw &&& (0x7FFFFFFF : UInt32)
      let outerArgBase := (wm1.projArgMark.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let wmPop := wm1.setProjSp topP
      let (stP, pRes) := wmProj ⟨a1, wmPop, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
        pStruct pField rebuilt outerArgBase projBase
      match pRes with
      | .done fVal =>
        if fVal != nullHandle then
          wmRunLoop fuel' outerDoDelta allowZeta stP fVal outerArgBase projBase
        else
          let (st2, stuckProj) := wmStateMkProj stP pStruct pField rebuilt
          if isSentinel32 stuckProj then
            ({ st2 with wm := (st2.wm.setArgSp outerArgBase).setProjSp projBase }, .fallback)
          else
            wmFinishStuck fuel' allowZeta st2 stuckProj outerArgBase projBase
      | other => (stP, other)
    else
      (⟨a1, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done rebuilt)
termination_by structural fuel

/-- Main Krivine Head Machine loop (`wmRunLoop`):
1. Unwinds `.app` onto `wm.argStack` and `.proj` onto `wm.projStack` (saving `argBase`
   and `doDelta` in the projection frame, and reducing the scrutinee with `doDelta = true`
   per `Core.lean:1214`).
2. Reduces `lam` (`wmBeta`), `letE` (`wmZeta`), `Nat` ops (`wmNatLit`), recursors (`wmIota`),
   and when `doDelta = true`, unfoldable definitions (`wmDelta`).
3. When stuck at a head, calls `wmFinishStuck` to rebuild arguments and pop pending `.proj`
   continuations without ever looping on stuck projections. -/
def wmRunLoop (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) : WmState × WmStepRes :=
  match fuel with
  | 0 => ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
  | fuel' + 1 =>
    if !isValidHandle32 cur then
      ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
    else
      let t := st.arena.exprTag cur
      if t == etagApp then
        let arg := st.arena.exprArg1 cur
        let fn := st.arena.exprArg0 cur
        let (st1, ok) := wmStatePushArg st arg
        if !ok then ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
        else wmRunLoop fuel' doDelta allowZeta st1 fn argBase projBase
      else if t == etagProj then
        let structCid := st.arena.exprArg0 cur
        let ex := st.arena.exprArg1 cur
        let fieldIdx := st.arena.extra0At ex
        let sub := st.arena.extra1At ex
        if !u32Lt fieldIdx (0x80000000 : UInt32) then
          ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
        else
          let fieldEncoded := fieldIdx |||
            (if doDelta then (0x80000000 : UInt32) else (0 : UInt32))
          let (st1, ok) := wmStatePushProj st structCid fieldEncoded argBase
          if !ok then ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
          else
            let curArgSp := st1.wm.argSp
            wmRunLoop fuel' doDelta allowZeta st1 sub curArgSp projBase
      else if t == etagLetE then
        let (st1, rZ) := wmZeta st cur allowZeta 1024
        match rZ with
        | .done red => wmRunLoop fuel' doDelta allowZeta st1 red argBase projBase
        | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if t == etagLam && u32Lt argBase st.wm.argSp then
        let (st1, rB) := wmBetaSpine st cur argBase projBase 1024
        match rB with
        | .done red => wmRunLoop fuel' doDelta allowZeta st1 red argBase projBase
        | .needBeta ty body a ab pb => (st1, .needBeta ty body a ab pb)
        | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if isConstTag t then
        let nArgs := st.wm.argSp - argBase
        -- 1. Try `Nat` literal acceleration (`wmNatLit`) when `nArgs ≥ 1`
        let (stN, natRes) :=
          if nArgs != (0 : UInt32) then wmNatLit fuel' st cur nArgs else (st, notFound32)
        if isSentinel32 natRes && natRes != notFound32 then
          ({ stN with wm := (stN.wm.setArgSp argBase).setProjSp projBase }, .fallback)
        else if natRes != notFound32 then
          wmRunLoop fuel' doDelta allowZeta stN natRes argBase projBase
        else
          -- 2. Try recursor ι-reduction (`wmIota`) when `kind == ckindRec`
          let cid := stN.arena.exprArg0 cur
          let kind := cmetaKind (stN.arena.env.consts.meta0At cid)
          let (stI, iotaRes) :=
            if kind == ckindRec && nArgs != (0 : UInt32) then
              wmIota fuel' stN cur nArgs argBase projBase
            else (stN, .done nullHandle)
          match iotaRes with
          | .done rIota =>
            if rIota != nullHandle then
              wmRunLoop fuel' doDelta allowZeta stI rIota argBase projBase
            else
              -- 3. Try δ-unfolding (`wmDelta`) when `doDelta = true`
              let (stD, dRes) := if doDelta then wmDelta stI cur 1024 else (stI, notFound32)
              if isSentinel32 dRes && dRes != notFound32 then
                ({ stD with wm := (stD.wm.setArgSp argBase).setProjSp projBase }, .fallback)
              else if dRes != notFound32 then
                wmRunLoop fuel' doDelta allowZeta stD dRes argBase projBase
              else
                wmFinishStuck fuel' allowZeta stD cur argBase projBase
          | other => (stI, other)
      else
        wmFinishStuck fuel' allowZeta st cur argBase projBase
termination_by structural fuel

end

/-- Top-level resumable Krivine Head Machine entry point (preserves LIFO stack bases). -/
@[inline] def wmRunStep (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState) (e : ExprId) :
    WmState × WmStepRes :=
  let aBase := st.wm.argSp
  let pBase := st.wm.projSp
  wmRunLoop fuel doDelta allowZeta st e aBase pBase

/-- Standalone Krivine Head Machine entry point (`wmRun`), returning a valid reduced
`ExprId` or `fallbackSentinel32` if certification or fallback is needed. -/
def wmRun (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState) (e : ExprId) :
    WmState × ExprId :=
  let aBase := st.wm.argSp
  let pBase := st.wm.projSp
  let (st1, res) := wmRunLoop fuel doDelta allowZeta st e aBase pBase
  match res with
  | .done out => (st1, out)
  | _ => ({ st1 with wm := (st1.wm.setArgSp aBase).setProjSp pBase }, fallbackSentinel32)

end Ix.ConIx
