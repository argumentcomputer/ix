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
mutual

def lvlLeqSplitParam : Nat → WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool
  | 0, st, _, _, _, _, _ => (st, false)
  | fuel + 1, st, p, u, ku, v, kv =>
    let ep := st.curEpoch
    let (a1, uz) := lvlSubstParamGo p (0 : UInt32) ep 64 st.arena u
    if isSentinel32 uz then ({ st with arena := a1 }, false)
    else
      let (a2, vz) := lvlSubstParamGo p (0 : UInt32) ep 64 a1 v
      if isSentinel32 vz then ({ st with arena := a2 }, false)
      else
        let (st1, okZ) := lvlLeqCore fuel { st with arena := a2 } uz ku vz kv
        if !okZ then (st1, false)
        else
          let (a3, lp) := st1.arena.mkLvlParam p ep
          if isSentinel32 lp then ({ st1 with arena := a3 }, false)
          else
            let (a4, lps) := a3.mkLvlSucc lp ep
            if isSentinel32 lps then ({ st1 with arena := a4 }, false)
            else
              let (a5, us) := lvlSubstParamGo p lps ep 64 a4 u
              if isSentinel32 us then ({ st1 with arena := a5 }, false)
              else
                let (a6, vs) := lvlSubstParamGo p lps ep 64 a5 v
                if isSentinel32 vs then ({ st1 with arena := a6 }, false)
                else lvlLeqCore fuel { st1 with arena := a6 } us ku vs kv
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
              lvlLeqSplitParam fuel st (st.arena.lvlArg0 u2) u ku v kv
            else if st.arena.lvlTag u2 == ltagMax then
              let ep := st.curEpoch
              let u2a := st.arena.lvlArg0 u2
              let u2b := st.arena.lvlArg1 u2
              let (a1, ia) := st.arena.mkLvlIMax u1 u2a ep
              let (a2, ib) := a1.mkLvlIMax u1 u2b ep
              if isSentinel32 ia || isSentinel32 ib then ({ st with arena := a2 }, false)
              else
                let (st1, ok1) := lvlLeqCore fuel { st with arena := a2 } ia ku v kv
                if !ok1 then (st1, false) else lvlLeqCore fuel st1 ib ku v kv
            else if st.arena.lvlTag u2 == ltagIMax then
              let ep := st.curEpoch
              let (a1, ia) := st.arena.mkLvlIMax u1 (st.arena.lvlArg1 u2) ep
              if isSentinel32 ia then ({ st with arena := a1 }, false)
              else
                let (st1, ok1) := lvlLeqCore fuel { st with arena := a1 } ia ku v kv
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
              lvlLeqSplitParam fuel st (st.arena.lvlArg0 v2) u ku v kv
            else if st.arena.lvlTag v2 == ltagMax then
              let ep := st.curEpoch
              let v2a := st.arena.lvlArg0 v2
              let v2b := st.arena.lvlArg1 v2
              let (a1, ia) := st.arena.mkLvlIMax v1 v2a ep
              let (a2, ib) := a1.mkLvlIMax v1 v2b ep
              if isSentinel32 ia || isSentinel32 ib then ({ st with arena := a2 }, false)
              else
                let (st1, ok1) := lvlLeqCore fuel { st with arena := a2 } u ku ia kv
                if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku ib kv
            else if st.arena.lvlTag v2 == ltagIMax then
              let ep := st.curEpoch
              let (a1, ia) := st.arena.mkLvlIMax v1 (st.arena.lvlArg1 v2) ep
              if isSentinel32 ia then ({ st with arena := a1 }, false)
              else
                let (st1, ok1) := lvlLeqCore fuel { st with arena := a1 } u ku ia kv
                if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
            else (st, false)
          else (st, false)
        if ok then
          if canCache then
            ({ stRes with lvlLeqC := stRes.lvlLeqC.insertSession key acceptVerdict32 stRes.curEpoch }, true)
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
      let lvlBase := st.wm.lvlSp
      let (wm1, okL) := pushConstLvlsLoop st.arena constExpr nLvls nLvls 0 st.wm
      if !okL then ({ st with wm := wm1.setLvlSp lvlBase }, fallbackSentinel32)
      else
        let (a1, res) := exprInstLevels wm1 lvlBase (UInt32.ofNat nLvls) st.curEpoch instFuel st.arena rawExpr
        let wm2 := wm1.setLvlSp lvlBase
        if isSentinel32 res then ({ st with arena := a1, wm := wm2 }, res)
        else
          let ic1 := st.instC.insertSession key res st.curEpoch
          ({ st with arena := a1, wm := wm2, instC := ic1 }, res)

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
  if exprMaskClosed a body then (a, wm, body)
  else if a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32) then (a, wm, arg)
  else if !exprMaskClosed a arg then (a, wm, fallbackSentinel32)
  else
    let envBase := wm.envSp
    let (wm1, ok) := wm.pushEnv arg
    if !ok then (a, wm, fallbackSentinel32)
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
    let (a1, wm1, red) := wmInst1 instFuel st.arena st.wm body arg st.curEpoch
    if isSentinel32 red then ({ st with arena := a1, wm := wm1 }, .fallback)
    else ({ st with arena := a1, wm := wm1 }, .done red)
  else
    (st, .needBeta ty body arg argBase projBase)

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
      if !exprMaskClosed a arg then (wm, cur, cnt)
      else
        let (wm1, ok) := (wm.setArgSp top).pushEnv arg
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
    let ⟨ar0, wm0, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ := st
    let envBase := wm0.envSp
    let (wm1, body, cnt) := wmBetaPeelLoop ar0 argBase 64 wm0 lamId (0 : UInt32)
    if cnt == (0 : UInt32) then
      (⟨ar0, wm1.setEnvSp envBase, wc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .fallback)
    else if exprMaskClosed ar0 body then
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
    let (a1, wm1, red) := wmInst1 instFuel st.arena st.wm body val st.curEpoch
    if isSentinel32 red then ({ st with arena := a1, wm := wm1 }, .fallback)
    else ({ st with arena := a1, wm := wm1 }, .done red)

/-- Post-`noteReadLim` continuation of `wmDeltaMiss` (zero-overhead proof hook). -/
@[inline] def wmDeltaAfterNote (st1 : WmState) (constExpr valId declReq : ExprId) (nLvls instFuel : Nat) :
    WmState × ExprId :=
  if Nat.beq nLvls 0 || !st1.arena.exprHasLP valId then (st1, valId)
  else
    let lvlBase := st1.wm.lvlSp
    let (wm1, ok) := pushConstLvlsLoop st1.arena constExpr nLvls nLvls 0 st1.wm
    if !ok then ({ st1 with wm := wm1.setLvlSp lvlBase }, fallbackSentinel32)
    else
      let (a1, unfolded) :=
        exprInstLevels wm1 lvlBase (UInt32.ofNat nLvls) st1.curEpoch instFuel st1.arena valId
      let wm2 := wm1.setLvlSp lvlBase
      if isSentinel32 unfolded then
        ({ st1 with arena := a1, wm := wm2 }, unfolded)
      else
        let dc1 := st1.deltaC.insert constExpr unfolded declReq (0 : UInt32) st1.curEpoch
        ({ st1 with arena := a1, wm := wm2, deltaC := dc1 }, unfolded)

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

/-- **`wmNatLitToCtor` (`Red.natLit`):**
Expand one layer of a `Nat` literal major (`0 ↦ Nat.zero`, `k+1 ↦ Nat.succ k`)
strictly gated on `capsHasNat taskCaps`. -/
def wmNatLitToCtor (st : WmState) (e : ExprId) : WmState × ExprId :=
  if !capsHasNat st.taskCaps || !isNatTag (st.arena.exprTag e) then (st, e)
  else
    let n := st.arena.exprNatVal e
    let st1 := st.noteReadLim (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
    match n with
    | 0 =>
      let (a1, z) := st1.arena.mkConst0 cidNatZero st1.curEpoch
      ({ st1 with arena := a1 }, z)
    | k + 1 =>
      let (a1, sHead) := st1.arena.mkConst0 cidNatSucc st1.curEpoch
      if isSentinel32 sHead then ({ st1 with arena := a1 }, sHead)
      else
        let (a2, litK) := a1.mkNatLit k st1.curEpoch
        if isSentinel32 litK then ({ st1 with arena := a2 }, litK)
        else
          let (a3, res) := a2.mkApp sHead litK st1.curEpoch
          ({ st1 with arena := a3 }, res)

/-- DoS-guarded `Nat` op evaluator matching `IxCK.Kernel.natOpResultExec` (`2^24` guard
on `Nat.pow` and `Nat.shiftLeft`, arbitrary precision via `--nat-cells`). -/
def wmNatOpEval (st : WmState) (cid : ConstId) (n1 n2 : Nat) : WmState × ExprId :=
  let ep := st.curEpoch
  if cid == cidNatPred then
    let (a1, r) := st.arena.mkNatLit (n1 - 1) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatAdd then
    let (a1, r) := st.arena.mkNatLit (n1 + n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatSub then
    let (a1, r) := st.arena.mkNatLit (n1 - n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatMul then
    let (a1, r) := st.arena.mkNatLit (n1 * n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatPow then
    if Nat.blt 16777216 n2 || (Nat.blt 2 n1 && Nat.blt 1 n2 && Nat.blt 0 (Nat.shiftRight n1 (16777216 / n2))) then
      (st, notFound32)
    else
      let (a1, r) := st.arena.mkNatLit (n1 ^ n2) ep
      ({ st with arena := a1 }, r)
  else if cid == cidNatDiv then
    let (a1, r) := st.arena.mkNatLit (n1 / n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatMod then
    let (a1, r) := st.arena.mkNatLit (n1 % n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatGcd then
    let (a1, r) := st.arena.mkNatLit (Nat.gcd n1 n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatLand then
    let (a1, r) := st.arena.mkNatLit (Nat.land n1 n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatLor then
    let (a1, r) := st.arena.mkNatLit (Nat.lor n1 n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatXor then
    let (a1, r) := st.arena.mkNatLit (Nat.xor n1 n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatShiftLeft then
    if Nat.blt 16777216 n2 then (st, notFound32)
    else
      let (a1, r) := st.arena.mkNatLit (Nat.shiftLeft n1 n2) ep
      ({ st with arena := a1 }, r)
  else if cid == cidNatShiftRight then
    let (a1, r) := st.arena.mkNatLit (Nat.shiftRight n1 n2) ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatBeq then
    let resCid := if Nat.beq n1 n2 then cidBoolTrue else cidBoolFalse
    let (a1, r) := st.arena.mkConst0 resCid ep
    ({ st with arena := a1 }, r)
  else if cid == cidNatBle then
    let resCid := if Nat.ble n1 n2 then cidBoolTrue else cidBoolFalse
    let (a1, r) := st.arena.mkConst0 resCid ep
    ({ st with arena := a1 }, r)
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
@[inline] def wmProjAfterNote (fLvl fInst : Nat) (st1 : WmState) (cs : ConstSoA) (pt : ProjTableSoA)
    (ti : Nat) (fieldIdx ctorCid numParams numLvls ctorArgBase cHead cArity outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  -- Check `FireSem`: if `structSort` is `Prop`, guard level at `us` must be `AlwaysZero`!
  let structSort := (pt.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let lvlBase := st1.wm.lvlSp
  let (wm2, okLvls) := pushConstLvlsLoop st1.arena cHead numLvls.toNat numLvls.toNat 0 st1.wm
  if !okLvls then ({ st1 with wm := (wm2.setLvlSp lvlBase).setArgSp ctorArgBase }, .fallback)
  else
    let (a1, fireOk) :=
      if !st1.arena.lvlIsAlwaysZero structSort then (st1.arena, true)
      else
        let gIdx := ((pt.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
        let guardLvl := (pt.guards.getD gIdx (0 : UInt32)) ||| (0 : UInt32)
        let (aG, instG) := lvlInstFromBufGo wm2 lvlBase numLvls st1.curEpoch fLvl st1.arena guardLvl
        if isSentinel32 instG then (aG, false)
        else (aG, aG.lvlIsAlwaysZero instG)
    if !fireOk then
      ({ st1 with arena := a1, wm := (wm2.setLvlSp lvlBase).setArgSp ctorArgBase }, .done nullHandle)
    else
      -- Extract `args[numParams + fieldIdx]` (top of ctorArg stack = arg 0!)
      let fieldPos := numParams + fieldIdx
      let fieldVal := wm2.argAt (wm2.argSp - (1 : UInt32) - fieldPos)
      let rawCtorTy := cs.typeIdAt ctorCid
      if telescopeSlotsAllNever a1 cArity.toNat rawCtorTy then
        -- Ultra-fast path: `pwCodeNever` is invariant under universe instantiation,
        -- so `Certs.skip` discharges every slot with ZERO `exprInstLevels` allocation!
        ({ st1 with arena := a1, wm := (wm2.setLvlSp lvlBase).setArgSp ctorArgBase }, .done fieldVal)
      else
        let st2a := { st1 with arena := a1, wm := wm2.setLvlSp lvlBase }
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
        let ctorArgBase := st.wm.argSp
        let (wm1, cHead, okUnw) := unwindAppToStackLoop st.arena fUnw st.wm subWhnf
        if !okUnw then ({ st with wm := wm1.setArgSp ctorArgBase }, .fallback)
        else
          let cArity := wm1.argSp - ctorArgBase
          let ht := st.arena.exprTag cHead
          if !isConstTag ht || st.arena.exprArg0 cHead != ctorCid ||
              cArity != numParams + numFields ||
              !Nat.beq (st.arena.exprConstLvlCount cHead) numLvls.toNat ||
              !cs.isVisibleAt ctorCid st.taskLimit then
            ({ st with wm := wm1.setArgSp ctorArgBase }, .done nullHandle)
          else
            let st1 := ({ st with wm := wm1 }).noteReadLim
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
@[inline] def wmIotaAfterCtorTy (st4 : WmState) (a3 : ConIxArena) (wm5 : WmArea)
    (rhsInst recTyInst ctorTyInst majPrep majorIdx rulePrefix needArgs
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmState × WmStepRes :=
  let (a4, rhsWithPrefix) :=
    applyStackSliceLoop wm5 recTop st4.curEpoch rulePrefix.toNat 0 a3 rhsInst
  if isSentinel32 rhsWithPrefix then
    ({ st4 with arena := a4, wm := wm5.setArgSp majArgBase }, .fallback)
  else
    let (a5, rhsApp) :=
      applyStackSliceLoop wm5 (wm5.argSp - (1 : UInt32) - ctorParams) st4.curEpoch nfields.toNat 0 a4 rhsWithPrefix
    if isSentinel32 rhsApp then
      ({ st4 with arena := a5, wm := wm5.setArgSp majArgBase }, .fallback)
    else
      let needParamsEq := (rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)
      let needIdxEq := majorIdx != rulePrefix
      let allSkip :=
        !needParamsEq && !needIdxEq &&
        telescopeSlotsAllNever a5 needArgs.toNat recTyInst &&
        telescopeSlotsAllNever a5 majArity.toNat ctorTyInst
      if allSkip then
        let wmDone := wm5.setArgSp (majArgBase - needArgs)
        ({ st4 with arena := a5, wm := wmDone }, .done rhsApp)
      else
        ({ st4 with arena := a5, wm := wm5 },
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
    if !exprMaskClosed a arg then (wm, false)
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
    wmIotaAfterCtorTy st6 st6.arena st6.wm rhsInst recTyInst ctorTyInst majPrep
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
        let (innerBody, canFuse) := peelNeverLamsLoop st5.arena totalArgs.toNat rhsInst
        if canFuse && totalArgs != (0 : UInt32) then
          let envBase := st5.wm.envSp
          let majFieldTop := st5.wm.argSp - (1 : UInt32) - ctorParams
          let (wmP1, ok1) := pushClosedStackSliceLoop st5.arena recTop rulePrefix.toNat 0 st5.wm
          let (wmP2, ok2) :=
            if ok1 then pushClosedStackSliceLoop st5.arena majFieldTop nfields.toNat 0 wmP1
            else (wmP1, false)
          if ok2 then
            if exprMaskClosed st5.arena innerBody then
              ({ st5 with wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, .done innerBody)
            else if st5.arena.exprTag innerBody == etagBVar && u32Lt (st5.arena.exprArg0 innerBody) totalArgs then
              let rep := wmP2.envAt (envBase + totalArgs - (1 : UInt32) - st5.arena.exprArg0 innerBody)
              ({ st5 with wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, .done rep)
            else
              let (aRed, red) := wmInstEnv wmP2 envBase totalArgs st5.curEpoch fInst st5.arena (0 : UInt32) innerBody
              if isSentinel32 red then
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp envBase).setArgSp majArgBase }, .fallback)
              else
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, .done red)
          else
            let wm3 := wmP2.setEnvSp envBase
            let (a4, rhsWithPrefix) :=
              applyStackSliceLoop wm3 recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
            if isSentinel32 rhsWithPrefix then
              ({ st5 with arena := a4, wm := wm3.setArgSp majArgBase }, .fallback)
            else
              let (a5, rhsApp) :=
                applyStackSliceLoop wm3 (wm3.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
              if isSentinel32 rhsApp then
                ({ st5 with arena := a5, wm := wm3.setArgSp majArgBase }, .fallback)
              else
                ({ st5 with arena := a5, wm := wm3.setArgSp (majArgBase - needArgs) }, .done rhsApp)
        else
          let (a4, rhsWithPrefix) :=
            applyStackSliceLoop st5.wm recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
          if isSentinel32 rhsWithPrefix then
            ({ st5 with arena := a4, wm := st5.wm.setArgSp majArgBase }, .fallback)
          else
            let (a5, rhsApp) :=
              applyStackSliceLoop st5.wm (st5.wm.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
            if isSentinel32 rhsApp then
              ({ st5 with arena := a5, wm := st5.wm.setArgSp majArgBase }, .fallback)
            else
              ({ st5 with arena := a5, wm := st5.wm.setArgSp (majArgBase - needArgs) }, .done rhsApp)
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
    let majArgBase := st2.wm.argSp
    let (wm1, cHead, okUnw) := unwindAppToStackLoop st2.arena fUnw st2.wm majPrep
    if !okUnw then ({ st2 with wm := wm1.setArgSp majArgBase }, .fallback)
    else
      let majArity := wm1.argSp - majArgBase
      let ht := st2.arena.exprTag cHead
      if !isConstTag ht then
        ({ st2 with wm := wm1.setArgSp majArgBase }, .done nullHandle)
      else
        let ctorCid := st2.arena.exprArg0 cHead
        let rulesSlice := cs.aux1At recCid
        let rStart := recRulesStart rulesSlice
        let rCount := recRulesCount rulesSlice
        let ruleIdx := findRecRuleLoop st2.arena.env.recRules ctorCid rCount rStart
        if ruleIdx == notFound32 || !cs.isVisibleAt ctorCid st2.taskLimit then
          ({ st2 with wm := wm1.setArgSp majArgBase }, .done nullHandle)
        else
          let rr := st2.arena.env.recRules
          let ri := ruleIdx.toNat
          let rFlags := (rr.flags.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let ctorParams := (rr.ctorParams.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let nfields := (rr.nfields.getD ri (0 : UInt32)) ||| (0 : UInt32)
          let rhsRaw := (rr.rhs.getD ri nullHandle) ||| (0 : UInt32)
          if (rFlags &&& rflagInert) != (0 : UInt32) || (rFlags &&& rflagPlain) == (0 : UInt32) then
            ({ st2 with wm := wm1.setArgSp majArgBase }, .fallback)
          else if majArity != ctorParams + nfields then
            ({ st2 with wm := wm1.setArgSp majArgBase }, .done nullHandle)
          else
            let ctorMeta := cs.meta0At ctorCid
            let ctorNumLvls := cmetaNumLvls ctorMeta
            if !Nat.beq (st2.arena.exprConstLvlCount cHead) ctorNumLvls.toNat ||
                u32Lt numLvls ctorNumLvls then
              ({ st2 with wm := wm1.setArgSp majArgBase }, .done nullHandle)
            else
              let lvlOff := numLvls.toNat - ctorNumLvls.toNat
              if !Nat.ble lvlOff 1 then
                ({ st2 with wm := wm1.setArgSp majArgBase }, .fallback)
              else
                let st3 := ({ st2 with wm := wm1 }).noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))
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

/-! ## Main Krivine Head Machine (`wmRunStep` + `wmIota` + `wmNatLit` + `wmRun`) -/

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
        let (st1, r0) := wmRunLoop fuel' true true st arg0 aSp0 pSp0
        match r0 with
        | .done w0 =>
          match wmRawNatLit? st1.arena w0 with
          | some n =>
            let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
            let (a1, res) := st2.arena.mkNatLit (n + 1) st2.curEpoch
            if isSentinel32 res then ({ st2 with arena := a1 }, fallbackSentinel32)
            else ({ st2 with arena := a1, wm := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)) }, res)
          | none => (st1, notFound32)
        | _ => ({ st1 with wm := (st1.wm.setArgSp aSp0).setProjSp pSp0 }, notFound32)
      else
        let opIdx := natOpIdxOfCid cid
        if opIdx == notFound32 || !capsHasNatOp st.taskCaps opIdx then (st, notFound32)
        else if !st.arena.env.consts.isVisibleAt cid st.taskLimit then (st, notFound32)
        else if cid == cidNatPred && u32Le (1 : UInt32) nArgs then
          let arg0 := st.wm.argAt (aSp0 - (1 : UInt32))
          if st.arena.exprHasFVar arg0 then (st, notFound32)
          else
          let (st1, r0) := wmRunLoop fuel' true true st arg0 aSp0 pSp0
          match r0 with
          | .done w0 =>
            match wmRawNatLit? st1.arena w0 with
            | some n =>
              let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cid + (1 : UInt32))
              let (st3, res) := wmNatOpEval st2 cid n 0
              if res == notFound32 || isSentinel32 res then (st3, res)
              else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
            | none => (st1, notFound32)
          | _ => ({ st1 with wm := (st1.wm.setArgSp aSp0).setProjSp pSp0 }, notFound32)
        else if cid != cidNatPred && u32Le (2 : UInt32) nArgs then
          let arg0 := st.wm.argAt (aSp0 - (1 : UInt32))
          let arg1 := st.wm.argAt (aSp0 - (2 : UInt32))
          if st.arena.exprHasFVar arg0 || st.arena.exprHasFVar arg1 then (st, notFound32)
          else
          let (st1, r0) := wmRunLoop fuel' true true st arg0 aSp0 pSp0
          match r0 with
          | .done w0 =>
            match wmRawNatLit? st1.arena w0 with
            | some n1 =>
              let (st2, r1) := wmRunLoop fuel' true true st1 arg1 st1.wm.argSp st1.wm.projSp
              match r1 with
              | .done w1 =>
                match wmRawNatLit? st2.arena w1 with
                | some n2 =>
                  let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt cid + (1 : UInt32))
                  let (st4, res) := wmNatOpEval st3 cid n1 n2
                  if res == notFound32 || isSentinel32 res then (st4, res)
                  else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
                | none => (st2, notFound32)
              | _ => ({ st2 with wm := (st2.wm.setArgSp aSp0).setProjSp pSp0 }, notFound32)
            | none => (st1, notFound32)
          | _ => ({ st1 with wm := (st1.wm.setArgSp aSp0).setProjSp pSp0 }, notFound32)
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
              let (st1, rMaj) := wmRunLoop fuel' true true { st0 with maxReadLim := (0 : UInt32) }
                majorRaw st0.wm.argSp st0.wm.projSp
              match rMaj with
              | .done majW =>
                let subReq := st1.maxReadLim
                let st1c := { st1 with
                  rawWhnfC := st1.rawWhnfC.insert majorRaw majW subReq st1.taskCaps st1.curEpoch
                  maxReadLim := u32Max savedLim subReq }
                wmIotaAfterMajor 1024 512 st1c cs recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop
                  outerArgBase outerProjBase
              | _ =>
                ({ st1 with
                   wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp
                   maxReadLim := u32Max savedLim st1.maxReadLim }, .fallback)
termination_by structural fuel

/-- Unwind stuck head `cur`: rebuilds pending arguments in `[argBase .. wm.argSp)` onto
`cur`, then pops any pending `.proj` continuations (`wmProj` → resume `wmRunLoop` on hit,
or rebuild stuck `.proj` and continue unwinding outer frames on miss — never re-looping!). -/
def wmFinishStuck (fuel : Nat) (allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) : WmState × WmStepRes :=
  match fuel with
  | 0 => ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
  | fuel' + 1 =>
    let (a1, wm1, rebuilt) := rebuildArgsLoop argBase st.curEpoch 1024 st.arena st.wm cur
    if isSentinel32 rebuilt then
      ({ st with arena := a1, wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
    else if u32Lt projBase wm1.projSp then
      let topP := wm1.projSp - (1 : UInt32)
      let pStruct := (wm1.projStruct.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pFieldRaw := (wm1.projField.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let outerDoDelta := (pFieldRaw &&& (0x80000000 : UInt32)) != (0 : UInt32)
      let pField := pFieldRaw &&& (0x7FFFFFFF : UInt32)
      let outerArgBase := (wm1.projArgMark.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let wmPop := wm1.setProjSp topP
      let (stP, pRes) := wmProj { st with arena := a1, wm := wmPop }
        pStruct pField rebuilt outerArgBase projBase
      match pRes with
      | .done fVal =>
        if fVal != nullHandle then
          wmRunLoop fuel' outerDoDelta allowZeta stP fVal outerArgBase projBase
        else
          let (a2, stuckProj) := stP.arena.mkProj pStruct pField rebuilt stP.curEpoch
          if isSentinel32 stuckProj then
            ({ stP with arena := a2, wm := (stP.wm.setArgSp outerArgBase).setProjSp projBase }, .fallback)
          else
            wmFinishStuck fuel' allowZeta { stP with arena := a2 } stuckProj outerArgBase projBase
      | other => (stP, other)
    else
      ({ st with arena := a1, wm := wm1 }, .done rebuilt)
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
        let (wm1, ok) := st.wm.pushArg (st.arena.exprArg1 cur)
        if !ok then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
        else wmRunLoop fuel' doDelta allowZeta { st with wm := wm1 } (st.arena.exprArg0 cur) argBase projBase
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
          let (wm1, ok) := st.wm.pushProj structCid fieldEncoded argBase
          if !ok then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
          else wmRunLoop fuel' doDelta allowZeta { st with wm := wm1 } sub wm1.argSp projBase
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
  wmRunLoop fuel doDelta allowZeta st e st.wm.argSp st.wm.projSp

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
