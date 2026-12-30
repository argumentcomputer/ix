module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Machine
public import IxCK.ConIx.Fast
public import IxCK.ConIx.Fallback
public import IxCK.ConIx.NbECache
public import IxCK.Kernel.Checker.NativeABI

@[expose] public section

/-!
# Zero-Phase-A-Bloat `CFK1` → `ConIx-KHM` Fast-Path Accelerator (`IxCK.ConIx.CfkFast`)

Engages `ConIx-KHM` (`checkValTaskFast`) directly on `modeCfk1` (`Init.cfka`, `InitStd.cfka`,
`Mathlib.cfka`) Phase-B tasks with **zero** extra Phase-A work and **zero** extra Phase-A RAM:
* Maintains a persistent worker-local `CfkWorkerState` inside `ConIxWorkerCache`:
  1. `keyMap : CfkKeyMap` — O(1) role-array + open-addressed `Key .anon → ConstId` map.
  2. `worker : ConIxWorker` — lazily mirrors referenced constants from `FinalHEnv .anon`
     into `worker.arena.env` **at most once per worker**, preserving monotone `EnvInv`
     and keeping all 6 epoch-stamped caches (`whnfCoreC`, `whnfC`, `inferC`, `inferIOC`,
     `defeqC`, `lvlLeqC`) 100% warm across sibling declarations!
  3. `exprMemo : HExprScratchMemo` — O(DAG size) epoch-stamped `HExpr → ExprId` cache
     leveraging `HExpr.hash` and `hexprEqFO` (`IxCC` 2-instruction `PtrEqReflect`).
* Remaps `Level.param` and `PropWhen` indices via `lps` into canonical `0..lps.length - 1`.
* Synthesizes `pwCode` in one single pass for unannotated `.thm` proofs (`valPreAnnotated = false`),
  verified strictly by `checkValTaskFast` (100% accept-only: any mismatch or edge case cleanly
  returns `fallbackVerdict32` so `IxCK.Native` handles it!).
* Strictly zero `modelModule` imports, zero `Std.HashMap`, zero `String`, zero `USize`,
  zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  HExpr HConstantVal HConstInfo HRecRule HProjTable FinalHEnv HDeclTask
  hHashKey hNonZeroHash32 keyEqArr hexprEqFO natListNodupFO hMetaBVarRaw hMetaFVarRaw
  projTableName reservedBasisNames keyListContainsFO optKeyEqFO)

local instance (priority := high) instBEqU8Cfk : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Cfk : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Cfk : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatCfk : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolCfk : BEq Bool := ⟨beqBool⟩

/-! ## Level & `PropWhen` Parameter Remapping (`lps ↦ 0..lps.length - 1`) -/

def cfkListIdxOf : List Nat → Nat → Nat → UInt32
  | [], _, _ => notFound32
  | x :: xs, target, i =>
    if Nat.beq x target then UInt32.ofNat i
    else cfkListIdxOf xs target (i + 1)

@[inline] def mkEnvMaxExactCfk (el : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  let fu := el.flagsAt u.toNat
  let fv := el.flagsAt v.toNat
  let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
  el.internRaw ltagMax u v fl

@[inline] def mkEnvIMaxExactCfk (el : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  let fu := el.flagsAt u.toNat
  let fv := el.flagsAt v.toNat
  let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))
  el.internRaw ltagIMax u v fl

@[inline] def mkArenaMaxExactCfk (a : ConIxArena) (u v epoch : UInt32) : ConIxArena × LevelId :=
  let fu := a.lvlFlags u
  let fv := a.lvlFlags v
  let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
  a.mkLvlRaw ltagMax u v fl epoch

@[inline] def mkArenaIMaxExactCfk (a : ConIxArena) (u v epoch : UInt32) : ConIxArena × LevelId :=
  let fu := a.lvlFlags u
  let fv := a.lvlFlags v
  let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))
  a.mkLvlRaw ltagIMax u v fl epoch

def cfkInternEnvLevel (el : EnvLevelSoA) (lps : List Nat) : Level → EnvLevelSoA × LevelId
  | .zero => (el, (0 : UInt32))
  | .succ u =>
    let (el1, uId) := cfkInternEnvLevel el lps u
    if isSentinel32 uId then (el1, uId) else el1.mkSucc uId
  | .max u v =>
    let (el1, uId) := cfkInternEnvLevel el lps u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := cfkInternEnvLevel el1 lps v
      if isSentinel32 vId then (el2, vId) else mkEnvMaxExactCfk el2 uId vId
  | .imax u v =>
    let (el1, uId) := cfkInternEnvLevel el lps u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := cfkInternEnvLevel el1 lps v
      if isSentinel32 vId then (el2, vId) else mkEnvIMaxExactCfk el2 uId vId
  | .param p =>
    let idx := cfkListIdxOf lps p 0
    if idx == notFound32 then (el, fallbackSentinel32) else el.mkParam idx

def cfkInternScratchLevel (a : ConIxArena) (lps : List Nat) (epoch : UInt32) :
    Level → ConIxArena × LevelId
  | .zero => (a, (0 : UInt32))
  | .succ u =>
    let (a1, uId) := cfkInternScratchLevel a lps epoch u
    if isSentinel32 uId then (a1, uId) else a1.mkLvlSucc uId epoch
  | .max u v =>
    let (a1, uId) := cfkInternScratchLevel a lps epoch u
    if isSentinel32 uId then (a1, uId)
    else
      let (a2, vId) := cfkInternScratchLevel a1 lps epoch v
      if isSentinel32 vId then (a2, vId) else mkArenaMaxExactCfk a2 uId vId epoch
  | .imax u v =>
    let (a1, uId) := cfkInternScratchLevel a lps epoch u
    if isSentinel32 uId then (a1, uId)
    else
      let (a2, vId) := cfkInternScratchLevel a1 lps epoch v
      if isSentinel32 vId then (a2, vId) else mkArenaIMaxExactCfk a2 uId vId epoch
  | .param p =>
    let idx := cfkListIdxOf lps p 0
    if idx == notFound32 then (a, fallbackSentinel32) else a.mkLvlParam idx epoch

def cfkEncodePwCode (lps : List Nat) (pw : PropWhen) : UInt32 :=
  match pw.toList? with
  | none => pwCodeNever
  | some [] => pwCodeAlways
  | some [p] =>
    let idx := cfkListIdxOf lps p 0
    if idx == notFound32 then pwCodeOverflow else pwCodeOfOne idx
  | some [p, q] =>
    let ip := cfkListIdxOf lps p 0
    let iq := cfkListIdxOf lps q 0
    if ip == notFound32 || iq == notFound32 then pwCodeOverflow
    else pwCodeOfTwo ip iq
  | some _ => pwCodeOverflow

/-! ## Fast Worker-Local `Key .anon → ConstId` Table (`CfkKeyMap`) -/

def cfkDummyKey : Key .anon := .role .nat

def mkFillKeysLoop : Nat → Array (Key .anon) → Array (Key .anon)
  | 0, acc => acc
  | 1, acc => acc.push cfkDummyKey
  | n + 2, acc => mkFillKeysLoop n ((acc.push cfkDummyKey).push cfkDummyKey)

/-- O(1) role-array + growable open-addressed `Key .anon → ConstId` table (zero `Std.HashMap`). -/
structure CfkKeyMap where
  roles  : Array UInt32
  hashes : Array UInt32
  keys   : Array (Key .anon)
  cids   : Array UInt32
  len    : UInt32
  cap    : UInt32
  mask   : UInt32
  deriving Inhabited

namespace CfkKeyMap

def empty (capHint : Nat := 1024) : CfkKeyMap :=
  let c := roundUpPow2 capHint 64 1048576
  let c32 := UInt32.ofNat c
  { roles  := mkFill32 128 notFound32
    hashes := mkFill32 c (0 : UInt32)
    keys   := mkFillKeysLoop c (Array.emptyWithCapacity c)
    cids   := mkFill32 c notFound32
    len    := (0 : UInt32)
    cap    := c32
    mask   := c32 - (1 : UInt32) }

def probeGetLoop (hashes cids : Array UInt32) (keys : Array (Key .anon))
    (mask h : UInt32) (k : Key .anon) : Nat → UInt32 → ConstId
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := (hashes.getD i (0 : UInt32)) ||| (0 : UInt32)
    if sh == (0 : UInt32) then notFound32
    else if sh == h && keyEqArr (keys.getD i cfkDummyKey) k then
      (cids.getD i notFound32) ||| (0 : UInt32)
    else
      probeGetLoop hashes cids keys mask h k fuel ((idx + (1 : UInt32)) &&& mask)

@[inline] def getRaw (m : CfkKeyMap) (k : Key .anon) : ConstId :=
  match k with
  | .role r => (m.roles.getD r.toIdx notFound32) ||| (0 : UInt32)
  | .id _ | .aux _ _ =>
    if m.cap == (0 : UInt32) then notFound32
    else
      let h := (hNonZeroHash32 (hHashKey k)) ||| (0 : UInt32)
      probeGetLoop m.hashes m.cids m.keys m.mask h k m.cap.toNat (h &&& m.mask)

def probeInsertLoop (mask cap h cid : UInt32) (k : Key .anon)
    (roles hashes cids : Array UInt32) (keys : Array (Key .anon)) :
    Nat → UInt32 → UInt32 → CfkKeyMap
  | 0, _, len => ⟨roles, hashes, keys, cids, len, cap, mask⟩
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let sh := (hashes.getD i (0 : UInt32)) ||| (0 : UInt32)
    if sh == (0 : UInt32) then
      ⟨roles, hashes.setIfInBounds i h, keys.setIfInBounds i k,
       cids.setIfInBounds i cid, len + (1 : UInt32), cap, mask⟩
    else if sh == h && keyEqArr (keys.getD i cfkDummyKey) k then
      ⟨roles, hashes, keys, cids.setIfInBounds i cid, len, cap, mask⟩
    else
      probeInsertLoop mask cap h cid k roles hashes cids keys fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldCap newCap newMask : UInt32)
    (oldHashes oldCids : Array UInt32) (oldKeys : Array (Key .anon)) :
    Nat → Nat → CfkKeyMap → CfkKeyMap
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if Nat.ble oldCap.toNat i then dst
    else
      let sh := (oldHashes.getD i (0 : UInt32)) ||| (0 : UInt32)
      if sh == (0 : UInt32) then
        rehashLoop oldCap newCap newMask oldHashes oldCids oldKeys fuel (i + 1) dst
      else
        let k := oldKeys.getD i cfkDummyKey
        let c := (oldCids.getD i notFound32) ||| (0 : UInt32)
        let ⟨rs, hs, ks, cs, ln, cp, msk⟩ := dst
        let dst1 := probeInsertLoop msk cp sh c k rs hs cs ks cp.toNat (sh &&& msk) ln
        rehashLoop oldCap newCap newMask oldHashes oldCids oldKeys fuel (i + 1) dst1

def rehash (m : CfkKeyMap) : CfkKeyMap :=
  let ⟨roles, oldHashes, oldKeys, oldCids, _, oldCap, _⟩ := m
  let newCap : UInt32 := oldCap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let dst0 : CfkKeyMap :=
    { roles  := roles
      hashes := mkFill32 newCap.toNat (0 : UInt32)
      keys   := mkFillKeysLoop newCap.toNat (Array.emptyWithCapacity newCap.toNat)
      cids   := mkFill32 newCap.toNat notFound32
      len    := (0 : UInt32)
      cap    := newCap
      mask   := newMask }
  rehashLoop oldCap newCap newMask oldHashes oldCids oldKeys oldCap.toNat 0 dst0

def insert (m : CfkKeyMap) (k : Key .anon) (cid : ConstId) : CfkKeyMap :=
  let cid := cid ||| (0 : UInt32)
  match k with
  | .role r =>
    let ⟨roles, hashes, keys, cids, len, cap, mask⟩ := m
    ⟨roles.setIfInBounds r.toIdx cid, hashes, keys, cids, len, cap, mask⟩
  | .id _ | .aux _ _ =>
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨roles, hashes, keys, cids, len, cap, mask⟩ := m1
    let h := (hNonZeroHash32 (hHashKey k)) ||| (0 : UInt32)
    probeInsertLoop mask cap h cid k roles hashes cids keys cap.toNat (h &&& mask) len

end CfkKeyMap

/-! ## Epoch-Stamped `HExpr → ExprId` DAG Memo (`HExprScratchMemo`) -/

def mkFillHExprLoop : Nat → Array (HExpr .anon) → Array (HExpr .anon)
  | 0, acc => acc
  | 1, acc => acc.push HExpr.dummy
  | n + 2, acc => mkFillHExprLoop n ((acc.push HExpr.dummy).push HExpr.dummy)

structure HExprScratchMemo where
  hashesLo : Array UInt32
  hashesHi : Array UInt32
  tagsLo   : Array UInt32
  tagsHi   : Array UInt32
  keys     : Array (HExpr .anon)
  vals     : Array UInt32
  stamps   : Array UInt32
  mask     : UInt32
  maxProbe : UInt32
  deriving Inhabited

namespace HExprScratchMemo

def empty (cap : Nat := 4096) (maxProbe : Nat := 8) : HExprScratchMemo :=
  let c := roundUpPow2 cap 64 65536
  let mp := natMin c (if Nat.blt maxProbe 1 then 1 else maxProbe)
  let c32 := UInt32.ofNat c
  { hashesLo := mkFill32 c (0 : UInt32)
    hashesHi := mkFill32 c (0 : UInt32)
    tagsLo   := mkFill32 c (0 : UInt32)
    tagsHi   := mkFill32 c (0 : UInt32)
    keys     := mkFillHExprLoop c (Array.emptyWithCapacity c)
    vals     := mkFill32 c notFound32
    stamps   := mkFill32 c (0 : UInt32)
    mask     := c32 - (1 : UInt32)
    maxProbe := UInt32.ofNat mp }

/-- Pointer-equality-accelerated (`PtrEqReflect`-certified in `IxCC`) structural equality on `HExpr`. -/
@[inline] def hexprEqFast (a b : HExpr .anon) : Bool :=
  hexprEqFO a b

def probeGetLoop (hashesLo hashesHi tagsLo tagsHi : Array UInt32) (keys : Array (HExpr .anon)) (vals stamps : Array UInt32)
    (mask epoch hLo hHi tLo tHi : UInt32) (e : HExpr .anon) (_trustHash : Bool) : Nat → UInt32 → ExprId
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then notFound32
    else if ((hashesLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == hLo &&
            ((hashesHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == hHi &&
            ((tagsLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == tLo &&
            ((tagsHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == tHi &&
            hexprEqFO (keys.getD i HExpr.dummy) e then
      (vals.getD i notFound32) ||| (0 : UInt32)
    else
      probeGetLoop hashesLo hashesHi tagsLo tagsHi keys vals stamps mask epoch hLo hHi tLo tHi e _trustHash fuel ((idx + (1 : UInt32)) &&& mask)

@[inline] def getRaw (m : HExprScratchMemo) (e : HExpr .anon) (tag : UInt64) (epoch : UInt32)
    (trustHash : Bool := false) : ExprId :=
  if epoch == (0 : UInt32) || Nat.beq m.hashesLo.size 0 then notFound32
  else
    let h := (e.hash &&& keyMask63) ||| (0 : UInt64)
    let tag := (tag &&& keyMask63) ||| (0 : UInt64)
    let idx := hash64 (h ^^^ (tag * (0x2545f4914f6cdd1d : UInt64))) &&& m.mask
    probeGetLoop m.hashesLo m.hashesHi m.tagsLo m.tagsHi m.keys m.vals m.stamps m.mask epoch
      (key64Lo h) (key64Hi h) (key64Lo tag) (key64Hi tag) e trustHash m.maxProbe.toNat idx

def probeSlotLoop (hashesLo hashesHi tagsLo tagsHi : Array UInt32) (keys : Array (HExpr .anon)) (stamps : Array UInt32)
    (mask epoch homeIdx hLo hHi tLo tHi : UInt32) (e : HExpr .anon) (_trustHash : Bool) : Nat → UInt32 → UInt32
  | 0, _ => homeIdx
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then idx
    else if ((hashesLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == hLo &&
            ((hashesHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == hHi &&
            ((tagsLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == tLo &&
            ((tagsHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == tHi &&
            hexprEqFO (keys.getD i HExpr.dummy) e then idx
    else probeSlotLoop hashesLo hashesHi tagsLo tagsHi keys stamps mask epoch homeIdx hLo hHi tLo tHi e _trustHash fuel ((idx + (1 : UInt32)) &&& mask)

def insert (m : HExprScratchMemo) (e : HExpr .anon) (tag : UInt64) (val epoch : UInt32)
    (trustHash : Bool := false) : HExprScratchMemo :=
  if epoch == (0 : UInt32) || Nat.beq m.hashesLo.size 0 then m
  else
    let h := (e.hash &&& keyMask63) ||| (0 : UInt64)
    let tag := (tag &&& keyMask63) ||| (0 : UInt64)
    let hLo := key64Lo h; let hHi := key64Hi h
    let tLo := key64Lo tag; let tHi := key64Hi tag
    let val := val ||| (0 : UInt32)
    let epoch := epoch ||| (0 : UInt32)
    let ⟨hashesLo, hashesHi, tagsLo, tagsHi, keys, vals, stamps, mask, maxProbe⟩ := m
    let homeIdx := hash64 (h ^^^ (tag * (0x2545f4914f6cdd1d : UInt64))) &&& mask
    let s := (probeSlotLoop hashesLo hashesHi tagsLo tagsHi keys stamps mask epoch homeIdx hLo hHi tLo tHi e trustHash maxProbe.toNat homeIdx).toNat
    ⟨hashesLo.setIfInBounds s hLo, hashesHi.setIfInBounds s hHi,
     tagsLo.setIfInBounds s tLo, tagsHi.setIfInBounds s tHi,
     keys.setIfInBounds s e, vals.setIfInBounds s val, stamps.setIfInBounds s epoch, mask, maxProbe⟩

def clearStamps (m : HExprScratchMemo) : HExprScratchMemo :=
  let ⟨hashesLo, hashesHi, tagsLo, tagsHi, keys, vals, stamps, mask, maxProbe⟩ := m
  ⟨hashesLo, hashesHi, tagsLo, tagsHi, keys, vals, clearArray32 stamps, mask, maxProbe⟩

end HExprScratchMemo

/-! ## Persistent Per-Worker `CFK1` Fast-Path State -/

structure CfkArenaState where
  worker      : ConIxWorker
  keyMap      : CfkKeyMap
  nextUserCid : ConstId
  exprMemo    : HExprScratchMemo
  envMemo     : HExprScratchMemo
  annotMemo   : EpochMap32
  memoEpoch   : UInt32
  deriving Inhabited

namespace CfkArenaState

def preInternParamsLoop : Nat → Nat → EnvLevelSoA → EnvLevelSoA
  | 0, _, el => el
  | rem + 1, i, el =>
    let (el1, _) := el.mkParam (UInt32.ofNat i)
    preInternParamsLoop rem (i + 1) el1

def init (isSmall : Bool) : CfkArenaState :=
  let env0 := ConIxEnv.empty (if isSmall then 128 else 1024) (if isSmall then 256 else 4096)
  let ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩ := env0
  let env1 : ConIxEnv := ⟨preInternParamsLoop 8 0 el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
  let exprCap := if isSmall then 4096 else 262144
  let cacheCap := if isSmall then 1024 else 16384
  let maxFv := if isSmall then 1024 else 4096
  { worker      := ConIxWorker.ofEnv env1 exprCap cacheCap maxFv
    keyMap      := CfkKeyMap.empty (if isSmall then 256 else 2048)
    nextUserCid := cidFirstUser
    exprMemo    := HExprScratchMemo.empty (if isSmall then 512 else 4096) 8
    envMemo     := HExprScratchMemo.empty (if isSmall then 512 else 16384) 8
    annotMemo   := EpochMap32.empty (if isSmall then 512 else 4096) 8
    memoEpoch   := initEpoch32 }

@[inline] def bumpMemoEpoch (st : CfkArenaState) : CfkArenaState :=
  let ⟨w, km, nuc, em, enm, am, ep⟩ := st
  let (ep', wrapped) := nextEpoch ep
  if wrapped then ⟨w, km, nuc, em.clearStamps, enm, am.clearStamps, ep'⟩
  else ⟨w, km, nuc, em, enm, am, ep'⟩

end CfkArenaState

/-- Live per-worker `CFK1` state stored in `ConIxWorkerCache.cfkState`:
direct zero-translation `NbEWorkerState` (preserving `ConIxWorkerCache` ABI compatibility). -/
abbrev CfkWorkerState := NbEWorkerState

/-! ## Step-Exact `capsSnap` Construction for `modeCfk1` -/

def computeCfkNatOpBitsLoop (ctx : FinalHEnv .anon) (tLim : Nat) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | rem + 1, acc =>
    let opIdx := UInt32.ofNat rem
    let cid := cidNatPred + opIdx
    let acc' :=
      match cidToRole? cid with
      | some r =>
        match ctx.findSlot? (.role r) with
        | some (slot, .defnInfo _ _ _) =>
          if slot != (0 : UInt32) && Nat.ble slot.toNat tLim then acc ||| capBitNatOp opIdx else acc
        | _ => acc
      | none => acc
    computeCfkNatOpBitsLoop ctx tLim rem acc'

/-- Build exact `capsSnap` for a `modeCfk1` task at `tLim`, strictly respecting
`ctx.natOps && tNatOpCount == envNatOpCount` and `ctx.hasAt tLim`. -/
def computeCfkCapsSnap (ctx : FinalHEnv .anon) (envNatOpCount tLim : Nat)
    (hN hS hP : Bool) (tNatOpCount : Nat) : UInt32 :=
  let effNatOps := ctx.natOps && Nat.beq tNatOpCount envNatOpCount
  let opBits := if effNatOps then computeCfkNatOpBitsLoop ctx tLim 15 (0 : UInt32) else (0 : UInt32)
  let hasEq := ctx.hasAt tLim (.role .eq)
  let hasQuot := ctx.hasAt tLim (.role .quot)
  let hasAnd := ctx.hasAt tLim (projTableName (.role .and))
  packCapsSnap hN hS hP hasEq hasQuot hasAnd
    (if effNatOps then UInt32.ofNat tNatOpCount else (0 : UInt32)) opBits

/-! ## Lazy On-Demand Constant Mirroring (`FinalHEnv .anon` → Worker-Local `ConIxEnv`) -/

/-- Sentinel stored in `CfkKeyMap` when mirroring a constant fails (preserves monotone `nuc`!). -/
def cfkFailedCid32 : ConstId := notFound32 - (1 : UInt32)

def cfkEnvInternBudget : Nat := 131072

def cfkPiSortArity : HExpr .anon → Nat → Option Nat
  | .forallE _ _ _ bd _, acc => cfkPiSortArity bd (acc + 1)
  | .sort _ _ _, acc => some acc
  | _, _ => none

/-- Collision-free 63-bit exact tag for `lps : List Nat` (length ≤ 4, params < 4096),
returning `0xFFFFFFFFFFFFFFFF` when out-of-range (caller skips `envMemo` cleanly). -/
def cfkPackLpsTag : List Nat → UInt64
  | [] => (1 : UInt64)
  | [a] =>
    if Nat.blt a 4096 then (2 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64))
    else (0xFFFFFFFFFFFFFFFF : UInt64)
  | [a, b] =>
    if Nat.blt a 4096 && Nat.blt b 4096 then
      (3 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64)) ||| (UInt64.ofNat b <<< (16 : UInt64))
    else (0xFFFFFFFFFFFFFFFF : UInt64)
  | [a, b, c] =>
    if Nat.blt a 4096 && Nat.blt b 4096 && Nat.blt c 4096 then
      (4 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64)) ||| (UInt64.ofNat b <<< (16 : UInt64)) |||
      (UInt64.ofNat c <<< (28 : UInt64))
    else (0xFFFFFFFFFFFFFFFF : UInt64)
  | [a, b, c, d] =>
    if Nat.blt a 4096 && Nat.blt b 4096 && Nat.blt c 4096 && Nat.blt d 4096 then
      (5 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64)) ||| (UInt64.ofNat b <<< (16 : UInt64)) |||
      (UInt64.ofNat c <<< (28 : UInt64)) ||| (UInt64.ofNat d <<< (40 : UInt64))
    else (0xFFFFFFFFFFFFFFFF : UInt64)
  | _ => (0xFFFFFFFFFFFFFFFF : UInt64)

/-- Reject internal empty-slot sentinel keys (never present in any real Lean environment)
so `FastEnvSim.keyInj` holds across all installed and empty `ConstSoA` slots. -/
def isReservedCfkEmptyKey : Key .anon → Bool
  | .aux (.aux _ .projTable) (.projFn _) => true
  | _ => false

/-- Register `k` in `keyMap` (allocating its pinned or user `ConstId`) and bind its
permanent `constKeys[cid] = k` without yet populating its `ConstSoA` entry. -/
def reserveCfkCid (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (k : Key .anon) :
    ConIxEnv × CfkKeyMap × ConstId × ConstId :=
  let cidOpt : Option ConstId := match k with
    | .role r => roleToCid? r
    | _ => none
  let usePin : Bool := match cidOpt with
    | some pin => cmetaKind (env.consts.meta0At pin) == ckindEmpty
    | none => false
  if usePin then
    let pin := match cidOpt with | some p => p | none => nuc
    (env.setConstKey pin k, km.insert k pin, nuc, pin)
  else
    let cid := nuc
    (env.setConstKey cid k, km.insert k cid, cid + (1 : UInt32), cid)

def cfkInternEnvLevels (lps : List Nat) :
    List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
  | [], el, acc => (true, el, acc)
  | u :: rest, el, acc =>
    let (el1, uid) := cfkInternEnvLevel el lps u
    if isSentinel32 uid then (false, el1, acc)
    else cfkInternEnvLevels lps rest el1 (acc.push uid)

def cfkNatListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && cfkNatListEq xs ys
  | _, _ => false

/-- Check `ctorLps` is an exact suffix of `recLps` with length difference `0` or `1`
(matching `EnvSim.recRulePlain` universe-parameter shift!). -/
def cfkRecLpsSuffixOk (recLps ctorLps : List Nat) : Bool :=
  if cfkNatListEq recLps ctorLps then true
  else match recLps with
    | _ :: rest => cfkNatListEq rest ctorLps
    | [] => false

def cfkRuleKeyMem (k : Key .anon) : List (HRecRule .anon) → Bool
  | [] => false
  | r :: rs => keyEqArr r.ctor k || cfkRuleKeyMem k rs

/-- Check that every recursor rule has a distinct constructor key so `rules.find?` is exact. -/
def cfkRecRulesUniqueCtors : List (HRecRule .anon) → Bool
  | [] => true
  | r :: rs => !cfkRuleKeyMem r.ctor rs && cfkRecRulesUniqueCtors rs

/-- If `isTypeSortPropEnv env tyId` relies on a constant `hcid`'s `pflagTypeAlwaysZero`,
raise `declLim` to `u32Max declLim (declLimitAt hcid)` so `isVisibleAt cid lim` always
implies `isVisibleAt hcid lim` (sound `EnvSim.proofFastConst` even across mutual blocks!). -/
def cfkEffDeclLimForTy (env : ConIxEnv) (tyId declLim : UInt32) : UInt32 :=
  let (head, _) := unwindEnvAppLoop env.exprs 256 tyId 0
  if isConstTag (infoTag (env.exprs.infoAt head)) then
    let hcid := env.exprs.arg0At head
    if Nat.blt hcid.toNat env.consts.size &&
       cmetaKind (env.consts.meta0At hcid) != ckindEmpty then
      u32Max declLim (env.consts.declLimitAt hcid)
    else declLim
  else declLim

/-- Raise `acc` to cover the `declLimit` of all constants referenced in `e` (`EnvExprSoA`)
up to `fuel` steps, ensuring `isVisibleAt recCid lim` implies every `rl.rhs` dependency is visible. -/
def cfkEnvExprMaxDeclLim (env : ConIxEnv) : Nat → ExprId → UInt32 → UInt32
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if !isValidHandle32 e || isScratchHandle e then acc
    else
      let info := env.exprs.infoAt e
      let t := infoTag info
      if isConstTag t then
        let cid := env.exprs.arg0At e
        if Nat.blt cid.toNat env.consts.size && cmetaKind (env.consts.meta0At cid) != ckindEmpty then
          u32Max acc (env.consts.declLimitAt cid)
        else acc
      else if t == etagApp || t == etagLam || t == etagForallE then
        let acc1 := cfkEnvExprMaxDeclLim env fuel (env.exprs.arg0At e) acc
        cfkEnvExprMaxDeclLim env fuel (env.exprs.arg1At e) acc1
      else if t == etagProj then
        let scid := env.exprs.arg0At e
        let acc0 :=
          if Nat.blt scid.toNat env.consts.size && cmetaKind (env.consts.meta0At scid) != ckindEmpty then
            u32Max acc (env.consts.declLimitAt scid)
          else acc
        let ex := env.exprs.arg1At e
        cfkEnvExprMaxDeclLim env fuel ((env.exprs.extra1.getD ex.toNat (0 : UInt32)) ||| (0 : UInt32)) acc0
      else if t == etagLetE then
        let ex := env.exprs.arg1At e
        let acc1 := cfkEnvExprMaxDeclLim env fuel (env.exprs.arg0At e) acc
        let acc2 := cfkEnvExprMaxDeclLim env fuel ((env.exprs.extra0.getD ex.toNat (0 : UInt32)) ||| (0 : UInt32)) acc1
        cfkEnvExprMaxDeclLim env fuel ((env.exprs.extra1.getD ex.toNat (0 : UInt32)) ||| (0 : UInt32)) acc2
      else acc

def cfkRecRulesMaxDeclLim (env : ConIxEnv) (buf : RecRuleSoA) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble buf.size i then acc
    else
      let cCid := (buf.ctorCid.getD i (0 : UInt32)) ||| (0 : UInt32)
      let acc1 :=
        if Nat.blt cCid.toNat env.consts.size && cmetaKind (env.consts.meta0At cCid) != ckindEmpty then
          u32Max acc (env.consts.declLimitAt cCid)
        else acc
      let rhsId := (buf.rhs.getD i nullHandle) ||| (0 : UInt32)
      let acc2 := cfkEnvExprMaxDeclLim env 64 rhsId acc1
      cfkRecRulesMaxDeclLim env buf rem (i + 1) acc2

def cfkAppendRecRules (dst src : RecRuleSoA) : RecRuleSoA :=
  let ⟨dcc, dcp, dnf, drh, dfl⟩ := dst
  let ⟨scc, scp, snf, srh, sfl⟩ := src
  ⟨ProjTableSoA.appendU32Loop scc scc.size 0 dcc,
   ProjTableSoA.appendU32Loop scp scp.size 0 dcp,
   ProjTableSoA.appendU32Loop snf snf.size 0 dnf,
   ProjTableSoA.appendU32Loop srh srh.size 0 drh,
   ProjTableSoA.appendU32Loop sfl sfl.size 0 dfl⟩

/- Mutually recursive lazy mirroring of constants and their `HExpr`s from `FinalHEnv .anon`
into worker-local `ConIxEnv` (`EnvExprSoA` + `ConstSoA` + `RecRuleSoA` + `ProjTableSoA`).
Every constant is mirrored AT MOST ONCE per worker and never overwritten! -/
mutual

def cfkMirrorConst (ctx : FinalHEnv .anon) (ceilLim : Nat) (fuel : Nat)
    (k : Key .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) :
    Bool × ConIxEnv × CfkKeyMap × ConstId × HExprScratchMemo × ConstId :=
  match fuel with
  | 0 => (false, env, km, nuc, enm, notFound32)
  | fuel' + 1 =>
    let hit := km.getRaw k
    if hit == cfkFailedCid32 then
      (false, env, km, nuc, enm, notFound32)
    else if hit != notFound32 then
      -- Already reserved/mirrored: enforce visibility `declLimit < ceilLim` if installed!
      if cmetaKind (env.consts.meta0At hit) != ckindEmpty then
        (u32Lt (env.consts.declLimitAt hit) (UInt32.ofNat ceilLim), env, km, nuc, enm, hit)
      else
        -- In-progress recursive reference (mutual inductive / ctor referencing ind)
        (true, env, km, nuc, enm, hit)
    else
      match ctx.findSlot? k with
      | none => (false, env, km, nuc, enm, notFound32)
      | some (slot, hci) =>
        if !Nat.ble slot.toNat ceilLim || slot == (0 : UInt32) ||
           isReservedCfkEmptyKey k || !u32Lt nuc (0x10000000 : UInt32) then
          (false, env, km, nuc, enm, notFound32)
        else
          let declLim : UInt32 := slot - (1 : UInt32)
          let (env0, km1, nuc1, cid) := reserveCfkCid env km nuc k
          match hci with
          | .projInfo _ => (false, env0, km1.insert k cfkFailedCid32, nuc1, enm, notFound32)
          | _ =>
            let cv := hci.toConstantVal
            let lps := cv.levelParams
            if !Nat.blt lps.length 64 || !natListNodupFO lps then
              (false, env0, km1.insert k cfkFailedCid32, nuc1, enm, notFound32)
            else
            let lpsTag := cfkPackLpsTag lps
            let nLvls := UInt32.ofNat lps.length
            let (okT, env1, km2, nuc2, enm1, tyId, _) :=
              cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' cv.type env0 km1 nuc1 enm cfkEnvInternBudget
            if !okT then
              -- Keep `nuc2` monotone and mark `k` failed so sub-mirrors in `env1` stay intact!
              (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
            else
              let declLimEff := cfkEffDeclLimForTy env1 tyId declLim
              match hci with
              | .axiomInfo _ =>
                let envF := installConstWithMasks env1 cid cv.name ckindAxiom hintOpaque false
                  nLvls tyId nullHandle 0 0 declLimEff 0 0
                (true, envF, km2, nuc2, enm1, cid)
              | .thmInfo _ _ =>
                let envF := installConstWithMasks env1 cid cv.name ckindThm hintOpaque false
                  nLvls tyId nullHandle 0 0 declLimEff 0 0
                (true, envF, km2, nuc2, enm1, cid)
              | .defnInfo _ valH hint =>
                let (okV, env2, km3, nuc3, enm2, valId, _) :=
                  cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' valH env1 km2 nuc2 enm1 cfkEnvInternBudget
                let safeVal := if okV then valId else nullHandle
                let (hKind, hHeight) := match hint with
                  | .abbrev => (hintAbbrev, (0 : UInt32))
                  | .regular h => (hintRegular, UInt32.ofNat h)
                  | .opaque => (hintOpaque, (0 : UInt32))
                let envF := installConstWithMasks env2 cid cv.name ckindDefn hKind okV
                  nLvls tyId safeVal hHeight 0 (cfkEffDeclLimForTy env2 tyId declLim) 0 0
                (true, envF, km3, nuc3, enm2, cid)
              | .ctorInfo _ nP nF _ _ =>
                if !Nat.blt nP 65536 || !Nat.blt nF 65536 then
                  (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                else
                let a0 := packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)
                let envF := installConstWithMasks env1 cid cv.name ckindCtor hintOpaque false
                  nLvls tyId nullHandle a0 (0 : UInt32) declLimEff 0 0
                (true, envF, km2, nuc2, enm1, cid)
              | .indInfo _ caps =>
                let okUnit := caps.unitlike && !keyListContainsFO reservedBasisNames cv.name &&
                  match cfkPiSortArity cv.type 0 with
                  | some n => Nat.beq n caps.unitParams
                  | none => false
                let cBits : UInt32 :=
                  (if okUnit then indCapUnitLike else 0) |||
                  (if caps.ruleK then indCapRuleK else 0)
                let envInd := installConstWithMasks env1 cid cv.name ckindInd hintOpaque false
                  nLvls tyId nullHandle cBits 0 declLimEff 0 0
                match ctx.findSlot? (projTableName cv.name) with
                | some (pSlot, .projInfo tbl) =>
                  let (ctorMatch, cSlot, etaCtorOk) := match ctx.findSlot? tbl.ctor with
                    | some (cs, .ctorInfo cvC cnP cnF _ _) =>
                      (Nat.ble cs.toNat ceilLim && cs != (0 : UInt32) &&
                       Nat.beq cvC.levelParams.length tbl.levelParams.length,
                       cs,
                       Nat.beq cnP tbl.numParams && Nat.beq cnF tbl.numFields &&
                       cfkNatListEq cvC.levelParams cv.levelParams)
                    | _ => (false, (0 : UInt32), false)
                  if !Nat.ble pSlot.toNat ceilLim || pSlot == (0 : UInt32) ||
                      !Nat.blt tbl.levelParams.length 64 || !natListNodupFO tbl.levelParams ||
                      !cfkNatListEq tbl.levelParams cv.levelParams || !ctorMatch ||
                      !Nat.blt tbl.numParams 65536 ||
                      !Nat.beq tbl.bodies.size tbl.numFields || !Nat.beq tbl.guards.length tbl.numFields ||
                      !Nat.blt (tbl.numParams + tbl.numFields) 0x100000000 then
                    (true, envInd, km2, nuc2, enm1, cid)
                  else
                    let (okC, env2, km3, nuc3, enm2, cCid) :=
                      cfkMirrorConst ctx ceilLim fuel' tbl.ctor envInd km2 nuc2 enm1
                    if !okC then (true, env2, km3, nuc3, enm2, cid)
                    else
                      let ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩ := env2
                      let (l1, sSortId) := cfkInternEnvLevel el0 tbl.levelParams tbl.structSort
                      let env2a : ConIxEnv := ⟨l1, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                      if isSentinel32 sSortId ||
                          (Ix.Kernel.Level.isEquiv tbl.structSort .zero == some true && !l1.isAlwaysZeroAt sSortId.toNat) then
                        (true, env2a, km3, nuc3, enm2, cid)
                      else
                        let (okBs, env3, km4, nuc4, enm3, bodyIds) :=
                          cfkInternProjBodies ctx ceilLim tbl.levelParams (cfkPackLpsTag tbl.levelParams) tbl.bodies
                            fuel' 0 env2a km3 nuc3 enm2 (emptyU32 tbl.bodies.size)
                        if !okBs then (true, env3, km4, nuc4, enm3, cid)
                        else
                          let ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ := env3
                          let (okGs, l2, guardIds) :=
                            cfkInternEnvLevels tbl.levelParams tbl.guards el3 (emptyU32 tbl.guards.length)
                          if !okGs || !Nat.blt pt3.structCid.size 16777216 ||
                              !Nat.blt pt3.bodies.size 0x100000000 || !Nat.blt pt3.guards.size 0x100000000 then
                            (true, ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                          else
                            let (pt', ptIdx) := pt3.pushTable cid cCid
                              (UInt32.ofNat tbl.levelParams.length) (UInt32.ofNat tbl.numParams)
                              sSortId bodyIds guardIds
                            let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (cSlot - (1 : UInt32))
                            let okEta := caps.eta && etaCtorOk &&
                              optKeyEqFO caps.etaCtor (some tbl.ctor) &&
                              Nat.beq caps.etaParams tbl.numParams &&
                              Nat.beq caps.etaFields tbl.numFields &&
                              !keyListContainsFO reservedBasisNames cv.name &&
                              !keyListContainsFO reservedBasisNames tbl.ctor
                            let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs3
                            let oldA0 := a0.getD cid.toNat 0
                            let a0' := if okEta then a0.setIfInBounds cid.toNat (oldA0 ||| indCapEta) else a0
                            let cs' : ConstSoA :=
                              ⟨m0, ty, val, a0', a1.setIfInBounds cid.toNat ptIdx,
                               dl.setIfInBounds cid.toNat effDeclLim, nLo, nHi, md, cp⟩
                            (true, ⟨l2, ex3, cs', rr3, pt', tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                | _ => (true, envInd, km2, nuc2, enm1, cid)
              | .recInfo _ mI rP rules _ =>
                if !Nat.blt mI 65536 || !Nat.blt rP 65536 then
                  (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                else
                let (okRs, env2, km3, nuc3, enm2, rBuf) :=
                  if Nat.ble rP mI && cfkRecRulesUniqueCtors rules then
                    cfkInternRecRules ctx slot.toNat lps lpsTag rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                  else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)
                let a0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)
                let (env3, a1, recDeclLim) :=
                  if okRs && !Nat.beq rBuf.size 0 && Nat.blt env2.recRules.size 16777216 && Nat.blt rBuf.size 256 then
                    let rStart := UInt32.ofNat env2.recRules.size
                    let rCnt := UInt32.ofNat rBuf.size
                    let ⟨elR, exR, csR, rrR, ptR, tkR, ckR, flR⟩ := env2
                    let envA : ConIxEnv := ⟨elR, exR, csR, cfkAppendRecRules rrR rBuf, ptR, tkR, ckR, flR⟩
                    (envA, packRecRulesSlice rStart rCnt,
                     cfkRecRulesMaxDeclLim envA rBuf rBuf.size 0 (cfkEffDeclLimForTy envA tyId declLim))
                  else (env2, (0 : UInt32), cfkEffDeclLimForTy env2 tyId declLim)
                let envF := installConstWithMasks env3 cid cv.name ckindRec hintOpaque false
                  nLvls tyId nullHandle a0 a1 recDeclLim 0 0
                (true, envF, km3, nuc3, enm2, cid)
              | .projInfo _ => (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
termination_by structural fuel

def cfkInternProjBodies (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64)
    (bodies : Array (HExpr .anon)) (fuel : Nat) (i : Nat)
    (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (acc : Array ExprId) :
    Bool × ConIxEnv × CfkKeyMap × ConstId × HExprScratchMemo × Array ExprId :=
  match fuel with
  | 0 => (Nat.ble bodies.size i, env, km, nuc, enm, acc)
  | fuel' + 1 =>
    if Nat.ble bodies.size i then (true, env, km, nuc, enm, acc)
    else
      let bH := bodies.getD i HExpr.dummy
      let (okB, env1, km1, nuc1, enm1, bid, _) :=
        cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bH env km nuc enm cfkEnvInternBudget
      if !okB then (false, env1, km1, nuc1, enm1, acc)
      else cfkInternProjBodies ctx ceilLim lps lpsTag bodies fuel' (i + 1) env1 km1 nuc1 enm1 (acc.push bid)
termination_by structural fuel

def cfkInternRecRules (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64) (rP fuel : Nat)
    (rules : List (HRecRule .anon)) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (buf : RecRuleSoA) :
    Bool × ConIxEnv × CfkKeyMap × ConstId × HExprScratchMemo × RecRuleSoA :=
  match fuel with
  | 0 => (match rules with | [] => true | _ => false, env, km, nuc, enm, buf)
  | fuel' + 1 =>
    match rules with
    | [] => (true, env, km, nuc, enm, buf)
    | rl :: rest =>
      let ctorLpsOk := match ctx.findSlot? rl.ctor with
        | some (cSlot, .ctorInfo cvC _ _ _ _) =>
          Nat.ble cSlot.toNat ceilLim && cfkRecLpsSuffixOk lps cvC.levelParams
        | _ => false
      if !Nat.blt rl.ctorParams 65536 || !Nat.blt rl.nfields 65536 ||
         !Nat.ble rl.ctorParams rP || !Nat.blt (rl.ctorParams + rl.nfields) 0x100000000 ||
         !ctorLpsOk then (false, env, km, nuc, enm, buf)
      else
      let (okC, env1, km1, nuc1, enm1, cCid) := cfkMirrorConst ctx ceilLim fuel' rl.ctor env km nuc enm
      if !okC then (false, env1, km1, nuc1, enm1, buf)
      else
        let (okR, env2, km2, nuc2, enm2, rhsId, _) :=
          cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' rl.rhs env1 km1 nuc1 enm1 cfkEnvInternBudget
        if !okR then (false, env2, km2, nuc2, enm2, buf)
        else
          let fl : UInt32 :=
            (match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
            (if rl.k then rflagIsK else 0) |||
            (if rl.eta then rflagIsEta else 0) |||
            (if rl.paramsBlind then rflagParamsBlind else 0)
          let (buf', _) := buf.pushRule cCid (UInt32.ofNat rl.ctorParams)
            (UInt32.ofNat rl.nfields) rhsId fl
          cfkInternRecRules ctx ceilLim lps lpsTag rP fuel' rest env2 km2 nuc2 enm2 buf'
termination_by structural fuel

def cfkInternEnvExpr (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64) (fuel : Nat)
    (e : HExpr .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (budget : Nat) :
    Bool × ConIxEnv × CfkKeyMap × ConstId × HExprScratchMemo × ExprId × Nat :=
  match fuel with
  | 0 => (false, env, km, nuc, enm, nullHandle, 0)
  | fuel' + 1 =>
    let canMemo := lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64)
    let hit := if canMemo then enm.getRaw e lpsTag (1 : UInt32) false else notFound32
    if hit != notFound32 then (true, env, km, nuc, enm, hit, budget)
    else if Nat.beq budget 0 || !u32Lt env.exprs.totalSize (393216 : UInt32) then (false, env, km, nuc, enm, nullHandle, 0)
    else
      let b0 := budget - 1
      match e with
      | .bvar _ _ i =>
        if !Nat.blt i 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
        else
        let (e1, id) := env.mkBVar (UInt32.ofNat i)
        if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
        else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
      | .fvar _ _ _ _ => (false, env, km, nuc, enm, nullHandle, b0)
      | .sort _ _ u =>
        let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
        let (l1, uid) := cfkInternEnvLevel levels lps u
        let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
        if isSentinel32 uid then (false, env1, km, nuc, enm, nullHandle, b0)
        else
          let (e1, id) := env1.mkSort uid
          if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
          else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
      | .const _ _ k us =>
        let (okC, env1, km1, nuc1, enm1, cid) := cfkMirrorConst ctx ceilLim fuel' k env km nuc enm
        if !okC then (false, env1, km1, nuc1, enm1, nullHandle, b0)
        else
          let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
          let (okU, l1, uIds) := cfkInternEnvLevels lps us levels (emptyU32 us.length)
          let env2 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
          if !okU then (false, env2, km1, nuc1, enm1, nullHandle, b0)
          else
            let (e1, id) := env2.mkConst cid uIds
            if isSentinel32 id then (false, e1, km1, nuc1, enm1, nullHandle, b0)
            else (true, e1, km1, nuc1, if canMemo then enm1.insert e lpsTag id (1 : UInt32) false else enm1, id, b0)
      | .app _ _ f a =>
        let (ok1, e1, km1, nuc1, enm1, fid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' f env km nuc enm b0
        if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
        else
          let (ok2, e2, km2, nuc2, enm2, aid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' a e1 km1 nuc1 enm1 b1
          if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
          else
            let (e3, id) := e2.mkApp fid aid
            if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
            else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
      | .lam _ _ ty bd bm =>
        let pw := cfkEncodePwCode lps bm.pw
        if !pwCodeValid pw then (false, env, km, nuc, enm, nullHandle, b0)
        else
        let (ok1, e1, km1, nuc1, enm1, tid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm b0
        if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
        else
          let (ok2, e2, km2, nuc2, enm2, bid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1
          if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
          else
            let (e3, id) := e2.mkLam tid bid pw
            if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
            else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
      | .forallE _ _ ty bd bm =>
        let pw := cfkEncodePwCode lps bm.pw
        if !pwCodeValid pw then (false, env, km, nuc, enm, nullHandle, b0)
        else
        let (ok1, e1, km1, nuc1, enm1, tid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm b0
        if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
        else
          let (ok2, e2, km2, nuc2, enm2, bid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1
          if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
          else
            let (e3, id) := e2.mkForallE tid bid pw
            if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
            else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
      | .letE _ _ _ _ _ _ =>
        (false, env, km, nuc, enm, nullHandle, b0)
      | .lit _ _ (.natVal n) =>
        let (e1, id) := env.mkNatLit n
        if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
        else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
      | .lit _ _ (.strVal s) =>
        let bs := s.toUTF8.data
        if !Nat.blt bs.size 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
        else
        let (e1, id) := env.mkStrLit bs
        if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
        else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
      | .proj _ _ sn i sub =>
        if !Nat.blt i 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
        else
        let (okC, e1, km1, nuc1, enm1, scid) := cfkMirrorConst ctx ceilLim fuel' sn env km nuc enm
        if !okC then (false, e1, km1, nuc1, enm1, nullHandle, b0)
        else
          let (ok1, e2, km2, nuc2, enm2, sid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' sub e1 km1 nuc1 enm1 b0
          if !ok1 then (false, e2, km2, nuc2, enm2, nullHandle, b1)
          else
            let (e3, id) := e2.mkProj scid (UInt32.ofNat i) sid
            if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b1)
            else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b1)
termination_by structural fuel

end

/-! ## Fast Single-Pass `HExpr → ScratchExprSoA` Translator (O(DAG) + `.thm` `pwCode` Synthesis!) -/

/-- Instantiate a `pwCode` using the universe levels attached to constant node `head`
(exact for ALL universe-polymorphic recursors, `casesOn`, `elim`, `id`, `ite`, `dite`!). -/
def pwCodeSubstConst (a : ConIxArena) (head pw : UInt32) : UInt32 :=
  if pw == pwCodeNever || pw == pwCodeAlways || !pwCodeValid pw then pw
  else
    let nLvls := a.exprConstLvlCount head
    if u32Lt pw pwCodeTwoBase then
      let p := (pw - pwCodeOneBase).toNat
      if Nat.blt p nLvls then a.lvlZeronessPwCode (a.exprConstLvlAt head p) else pwCodeOverflow
    else
      let (p, q) := decodePair16 (pw - pwCodeTwoBase)
      if Nat.blt p.toNat nLvls && Nat.blt q.toNat nLvls then
        pwCodeInter (a.lvlZeronessPwCode (a.exprConstLvlAt head p.toNat))
          (a.lvlZeronessPwCode (a.exprConstLvlAt head q.toNat))
      else pwCodeOverflow

/-- Exact `pwCode` of a constant head application `head a_0 ... a_{nArgs-1}` from
its stored `ConstSoA.typeId` (`pwCode` instantiated with `head`'s universe levels!). -/
def constAppPwCode (a : ConIxArena) (head : ExprId) (_nArgs : Nat) : UInt32 :=
  if isProofFastExpr a head then pwCodeAlways
  else
    let cid := a.exprArg0 head
    if !Nat.blt cid.toNat a.env.consts.size then pwCodeOverflow
    else
      let cs := a.env.consts
      let rawTy := cs.typeIdAt cid
      if rawTy == nullHandle then pwCodeOverflow
      else if a.exprTag rawTy == etagForallE then
        pwCodeSubstConst a head (a.exprPwCode rawTy)
      else if isTypeSortPropArena a rawTy then pwCodeAlways
      else pwCodeOverflow

/-- Exact Pass-1 `pwCode` synthesizer for unannotated `.thm` lambda bodies (`valPreAnnotated = false`).
Returns a valid `pwCode` (`pwCodeAlways`, `pwCodeNever`, `pwCodeOfOne`, `pwCodeOfTwo`) or `pwCodeOverflow`. -/
def synthLamBodyPwCode (a : ConIxArena) : Nat → ExprId → UInt64 → UInt32
  | 0, _, _ => pwCodeOverflow
  | fuel + 1, e, bvarPropMask =>
    if isProofFastExpr a e then pwCodeAlways
    else
      let t := a.exprTag e
      if t == etagLam then a.exprPwCode e
      else if t == etagSort || t == etagForallE || isNatTag t || t == etagStrLit then pwCodeNever
      else if t == etagBVar then
        let idx := (a.exprArg0 e).toNat
        if Nat.blt idx 62 && ((bvarPropMask >>> UInt64.ofNat idx) &&& (1 : UInt64)) != (0 : UInt64) then
          pwCodeAlways
        else pwCodeOverflow
      else if t == etagApp then
        let (head, nArgs) := unwindArenaAppLoop a 64 e 0
        let ht := a.exprTag head
        if ht == etagBVar then
          let idx := (a.exprArg0 head).toNat
          if Nat.blt idx 62 && ((bvarPropMask >>> UInt64.ofNat idx) &&& (1 : UInt64)) != (0 : UInt64) then
            pwCodeAlways
          else pwCodeOverflow
        else if isConstTag ht then
          constAppPwCode a head nArgs
        else if ht == etagLam then
          a.exprPwCode head
        else if ht == etagProj then
          synthLamBodyPwCode a fuel head bvarPropMask
        else pwCodeOverflow
      else if t == etagLetE then
        let b0 := a.extra1At (a.exprArg1 e)
        let domIsProp := isTypeSortPropArena a (a.exprArg0 e)
        let mask' := ((bvarPropMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
        synthLamBodyPwCode a fuel b0 mask'
      else if t == etagProj then
        let scid := a.exprArg0 e
        let cs := a.env.consts
        let ti := (cs.aux1At scid).toNat
        if Nat.blt 0 ti && Nat.blt ti a.env.projTbls.structSort.size then
          let ss := (a.env.projTbls.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)
          if a.lvlIsAlwaysZero ss then pwCodeAlways else pwCodeOverflow
        else pwCodeOverflow
      else pwCodeOverflow

/-- Quick syntactic proof-term classifier for unannotated `.thm` bodies (`valPreAnnotated = false`). -/
def isSynthProofTerm (a : ConIxArena) (e : ExprId) (bvarPropMask : UInt64) : Bool :=
  synthLamBodyPwCode a 8 e bvarPropMask == pwCodeAlways

/-- Walk the `nPrev`-th binder domain of `rawTy` to check if slot `nPrev` is a `Prop` slot
under `head`'s universe levels (extends `npMask` to universe-polymorphic eliminators like `Or.rec.{0}`!). -/
def nthBinderDomainAt (a : ConIxArena) : Nat → ExprId → ExprId
  | 0, ty => if a.exprTag ty == etagForallE then a.exprArg0 ty else nullHandle
  | n + 1, ty => if a.exprTag ty == etagForallE then nthBinderDomainAt a n (a.exprArg1 ty) else nullHandle

/-- Determine whether argument `a` of `app f a` sits in a `0`-bit proof slot of `f`'s head constant
(including universe-polymorphic `Prop`-instantiated recursors/eliminators!). -/
def appArgIsProofSlot (a : ConIxArena) (fId : ExprId) : Bool :=
  let (head, nPrev) := unwindArenaAppLoop a 64 fId 0
  if isConstTag (a.exprTag head) then
    let cid := a.exprArg0 head
    if Nat.blt cid.toNat a.env.consts.size then
      let cs := a.env.consts
      if !npMaskShouldCompare (cs.npMaskLoAt cid) (cs.npMaskHiAt cid) nPrev then true
      else
        -- Check if the `nPrev`-th binder domain is a `∀` whose `pwCode` instantiates to `pwCodeAlways`!
        let rawTy := cs.typeIdAt cid
        if rawTy != nullHandle && Nat.blt nPrev 32 then
          let dom := nthBinderDomainAt a nPrev rawTy
          if dom != nullHandle && a.exprTag dom == etagForallE then
            pwCodeSubstConst a head (a.exprPwCode dom) == pwCodeAlways
          else false
        else false
    else false
  else false

def cfkInternScratchLevels (lps : List Nat) (epoch : UInt32) :
    List Level → ConIxArena → Array LevelId → Bool × ConIxArena × Array LevelId
  | [], a, acc => (true, a, acc)
  | u :: rest, a, acc =>
    let (a1, uid) := cfkInternScratchLevel a lps epoch u
    if isSentinel32 uid then (false, a1, acc)
    else cfkInternScratchLevels lps epoch rest a1 (acc.push uid)

/-- Check whether `e` is a predicate type `∀ ..., Sort 0` (i.e. `... → Prop`). -/
def isPredTypeArena (a : ConIxArena) : Nat → ExprId → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let t := a.exprTag e
    if t == etagSort then a.lvlIsAlwaysZero (a.exprArg0 e)
    else if t == etagForallE then isPredTypeArena a fuel (a.exprArg1 e)
    else false

/-- Check whether `e` is a `Prop`-typed expression (`isTypeSortPropArena` OR a `bvar`/app headed
by a local predicate variable in `bvPredMask`). -/
def isSynthPropType (a : ConIxArena) (e : ExprId) (bvPredMask : UInt64) : Bool :=
  if isTypeSortPropArena a e then true
  else
    let t := a.exprTag e
    if t == etagBVar then
      let idx := (a.exprArg0 e).toNat
      if Nat.blt idx 62 then ((bvPredMask >>> UInt64.ofNat idx) &&& (1 : UInt64)) != (0 : UInt64)
      else false
    else if t == etagApp then
      let (head, _) := unwindArenaAppLoop a 64 e 0
      if a.exprTag head == etagBVar then
        let idx := (a.exprArg0 head).toNat
        if Nat.blt idx 62 then ((bvPredMask >>> UInt64.ofNat idx) &&& (1 : UInt64)) != (0 : UInt64)
        else false
      else isTypeSortPropArena a head
    else false

/-- Check that every level-parameter index encoded in `pw` is `< numLvls`. -/
@[inline] def pwCodeParamsBounded (pw numLvls : UInt32) : Bool :=
  if pw == pwCodeNever || pw == pwCodeAlways then true
  else if !pwCodeValid pw then false
  else if u32Lt pw pwCodeTwoBase then
    u32Lt (pw - pwCodeOneBase) numLvls
  else
    let (p, q) := decodePair16 (pw - pwCodeTwoBase)
    u32Lt p numLvls && u32Lt q numLvls

/-- O(DAG)-memoized translation of `e : HExpr .anon` into worker-local `ScratchExprSoA`:
* Lazily mirrors any unseen constant into `ConIxEnv` (`declLimit < taskLimit`).
* Remaps all `Level.param`s via `lps` (failing closed if any param is out of `lps`).
* When `synthPw = false` (`preAnnotated = true`): preserves exact `bm.pw`.
* When `synthPw = true` (`valPreAnnotated = false` on `.thm`s): synthesizes `pwCode`
  in one single pass via `expectProp` + `bvarPropMask` + `bvarPredMask` + `npMask` propagation!
* `trustHash` is retained for signature compatibility only; `HExprScratchMemo`
  always verifies structural `hexprEqFO` equality (zero hash-collision trust). -/
def cfkTranslateToScratchGo (ctx : FinalHEnv .anon) (taskLimit : Nat) (lps : List Nat)
    (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32)
    (fuel : Nat) (e : HExpr .anon) (expectProp : Bool) (bvMask predMask : UInt64)
    (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (memo enm : HExprScratchMemo) :
    Bool × ConIxArena × CfkKeyMap × ConstId × HExprScratchMemo × HExprScratchMemo × ExprId :=
  match fuel with
  | 0 => (false, a, km, nuc, memo, enm, nullHandle)
  | fuel + 1 =>
    let memoTag : UInt64 :=
      if !synthPw then (0 : UInt64)
      else
        let effMask :=
          if Nat.beq (hMetaBVarRaw e.metaW).toNat 0 then (0 : UInt64)
          else bvMask ^^^ (predMask * (0x9e3779b97f4a7c15 : UInt64))
        ((effMask <<< (1 : UInt64)) ||| (if expectProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
    let memoHit := memo.getRaw e memoTag memoEpoch trustHash
    if memoHit != notFound32 then
      (true, a, km, nuc, memo, enm, memoHit)
    else
      match e with
      | .bvar _ _ i =>
        if !Nat.blt i 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
        else
        let (a1, id) := a.mkBVar (UInt32.ofNat i) arEpoch
        if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
        else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id)
      | .fvar _ _ _ _ => (false, a, km, nuc, memo, enm, nullHandle)
      | .sort _ _ u =>
        let (a1, uid) := cfkInternScratchLevel a lps arEpoch u
        if isSentinel32 uid then (false, a1, km, nuc, memo, enm, nullHandle)
        else
          let (a2, id) := a1.mkSort uid arEpoch
          if isSentinel32 id then (false, a2, km, nuc, memo, enm, nullHandle)
          else (true, a2, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id)
      | .const _ _ k us =>
        let hit := km.getRaw k
        let (okC, a1, km1, nuc1, enm1, cid) :=
          if hit == cfkFailedCid32 then
            (false, a, km, nuc, enm, notFound32)
          else if hit != notFound32 then
            if cmetaKind (a.env.consts.meta0At hit) != ckindEmpty &&
               u32Lt (a.env.consts.declLimitAt hit) (UInt32.ofNat taskLimit) then
              (true, a, km, nuc, enm, hit)
            else (false, a, km, nuc, enm, notFound32)
          else
            let ⟨eb0, sl0, se0⟩ := a
            let env0 := eb0.get
            let (okM, env1, km', nuc', enm', cid') := cfkMirrorConst ctx taskLimit 256 k env0 km nuc enm
            (okM, ⟨ConIxEnvBox.wrap env1, sl0, se0⟩, km', nuc', enm', cid')
        if !okC then (false, a1, km1, nuc1, memo, enm1, nullHandle)
        else
          let (okU, a2, uIds) := cfkInternScratchLevels lps arEpoch us a1 (emptyU32 us.length)
          if !okU then (false, a2, km1, nuc1, memo, enm1, nullHandle)
          else
            let (a3, id) := a2.mkConst cid uIds arEpoch
            if isSentinel32 id then (false, a3, km1, nuc1, memo, enm1, nullHandle)
            else (true, a3, km1, nuc1, memo.insert e memoTag id memoEpoch trustHash, enm1, id)
      | .app _ _ f arg =>
        let (ok1, a1, km1, nuc1, m1, enm1, fid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel f expectProp bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let argExpProp := synthPw && appArgIsProofSlot a1 fid
          let (ok2, a2, km2, nuc2, m2, enm2, aid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel arg argExpProp bvMask predMask a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let (a3, id) := a2.mkApp fid aid arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
            else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id)
      | .lam _ _ ty bd bm =>
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let (ok2, a2, km2, nuc2, m2, enm2, bid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd expectProp bvMask' predMask' a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let pw :=
              if !synthPw then cfkEncodePwCode lps bm.pw
              else if expectProp then pwCodeAlways
              else
                let spw := synthLamBodyPwCode a2 8 bid bvMask'
                if pwCodeValid spw then spw else pwCodeNever
            if !pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length) then
              (false, a2, km2, nuc2, m2, enm2, nullHandle)
            else
            let (a3, id) := a2.mkLam tid bid pw arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
            else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id)
      | .forallE _ _ ty bd bm =>
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
          let (ok2, a2, km2, nuc2, m2, enm2, bid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd false bvMask' predMask' a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let pw :=
              if !synthPw then cfkEncodePwCode lps bm.pw
              else if isSynthPropType a2 bid predMask' then pwCodeAlways
              else pwCodeNever
            if !pwCodeValid pw || !pwCodeParamsBounded pw (UInt32.ofNat lps.length) then
              (false, a2, km2, nuc2, m2, enm2, nullHandle)
            else
            let (a3, id) := a2.mkForallE tid bid pw arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m2, enm2, nullHandle)
            else (true, a3, km2, nuc2, m2.insert e memoTag id memoEpoch trustHash, enm2, id)
      | .letE _ _ ty vl bd _ =>
        let (ok1, a1, km1, nuc1, m1, enm1, tid) :=
          cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm
        if !ok1 then (false, a1, km1, nuc1, m1, enm1, nullHandle)
        else
          let domIsProp := synthPw && isSynthPropType a1 tid predMask
          let domIsPred := synthPw && isPredTypeArena a1 32 tid
          let (ok2, a2, km2, nuc2, m2, enm2, vid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel vl domIsProp bvMask predMask a1 km1 nuc1 m1 enm1
          if !ok2 then (false, a2, km2, nuc2, m2, enm2, nullHandle)
          else
            let bvMask' := ((bvMask <<< (1 : UInt64)) ||| (if domIsProp then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            let predMask' := ((predMask <<< (1 : UInt64)) ||| (if domIsPred then (1 : UInt64) else (0 : UInt64))) &&& keyMask63
            let (ok3, a3, km3, nuc3, m3, enm3, bid) :=
              cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel bd expectProp bvMask' predMask' a2 km2 nuc2 m2 enm2
            if !ok3 then (false, a3, km3, nuc3, m3, enm3, nullHandle)
            else
              let (a4, id) := a3.mkLetE tid vid bid arEpoch
              if isSentinel32 id then (false, a4, km3, nuc3, m3, enm3, nullHandle)
              else (true, a4, km3, nuc3, m3.insert e memoTag id memoEpoch trustHash, enm3, id)
      | .lit _ _ (.natVal n) =>
        let (a1, id) := a.mkNatLit n arEpoch
        if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
        else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id)
      | .lit _ _ (.strVal s) =>
        let bs := s.toUTF8.data
        if !Nat.blt bs.size 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
        else
        let (a1, id) := a.mkStrLit bs arEpoch
        if isSentinel32 id then (false, a1, km, nuc, memo, enm, nullHandle)
        else (true, a1, km, nuc, memo.insert e memoTag id memoEpoch trustHash, enm, id)
      | .proj _ _ sn i sub =>
        if !Nat.blt i 0x100000000 then (false, a, km, nuc, memo, enm, nullHandle)
        else
        let hit := km.getRaw sn
        let (okC, a1, km1, nuc1, enm1, scid) :=
          if hit == cfkFailedCid32 then
            (false, a, km, nuc, enm, notFound32)
          else if hit != notFound32 then
            if cmetaKind (a.env.consts.meta0At hit) != ckindEmpty &&
               u32Lt (a.env.consts.declLimitAt hit) (UInt32.ofNat taskLimit) then
              (true, a, km, nuc, enm, hit)
            else (false, a, km, nuc, enm, notFound32)
          else
            let ⟨eb0, sl0, se0⟩ := a
            let env0 := eb0.get
            let (okM, env1, km', nuc', enm', cid') := cfkMirrorConst ctx taskLimit 256 sn env0 km nuc enm
            (okM, ⟨ConIxEnvBox.wrap env1, sl0, se0⟩, km', nuc', enm', cid')
        if !okC then (false, a1, km1, nuc1, memo, enm1, nullHandle)
        else
          let (ok1, a2, km2, nuc2, m1, enm2, sid) :=
            cfkTranslateToScratchGo ctx taskLimit lps synthPw trustHash arEpoch memoEpoch fuel sub false bvMask predMask a1 km1 nuc1 memo enm1
          if !ok1 then (false, a2, km2, nuc2, m1, enm2, nullHandle)
          else
            let (a3, id) := a2.mkProj scid (UInt32.ofNat i) sid arEpoch
            if isSentinel32 id then (false, a3, km2, nuc2, m1, enm2, nullHandle)
            else (true, a3, km2, nuc2, m1.insert e memoTag id memoEpoch trustHash, enm2, id)

/-! ## Exact On-Demand Scratch `pwCode` Annotator for Unannotated `.thm` Proofs -/

/-- Helper for Pass-2 `forallE` body `pwCode` computation (`inferFuel = 256` at runtime). -/
@[inline] def cfkAnnotForallEPw (inferFuel : Nat) (w2 : ConIxWorker) (b' : ExprId) :
    ConIxWorker × UInt32 :=
  if isTypeSortPropArena w2.arena b' then (w2, pwCodeAlways)
  else if w2.arena.exprTag b' == etagSort then (w2, pwCodeNever)
  else if w2.arena.exprTag b' == etagForallE then (w2, w2.arena.exprPwCode b')
  else
    let (wS0, sb0) := inferKhm inferFuel true w2 b'
    let (wS, sb) :=
      if isSentinel32 sb0 && wS0.arena.exprHasLetProj b' then inferKhm inferFuel false wS0 b'
      else (wS0, sb0)
    if isSentinel32 sb then (wS, pwCodeOverflow)
    else
      let (wV, vLvl) := ensureSortKhm inferFuel wS sb
      if isSentinel32 vLvl then (wV, pwCodeOverflow)
      else (wV, wV.arena.lvlZeronessPwCode vLvl)

/-- Helper for Pass-2 `lam` body `pwCode` computation (`inferFuel = 256` at runtime). -/
@[inline] def cfkAnnotLamPw (inferFuel : Nat) (w2 : ConIxWorker) (b' : ExprId) (expectProp : Bool) :
    ConIxWorker × UInt32 :=
  if expectProp then (w2, pwCodeAlways)
  else if w2.arena.exprTag b' == etagLam then (w2, w2.arena.exprPwCode b')
  else if isProofFastExpr w2.arena b' then (w2, pwCodeAlways)
  else
    let (wI0, bt0) := inferKhm inferFuel true w2 b'
    let (wI, bt) :=
      if isSentinel32 bt0 && wI0.arena.exprHasLetProj b' then inferKhm inferFuel false wI0 b'
      else (wI0, bt0)
    if isSentinel32 bt then (wI, pwCodeOverflow)
    else if isTypeSortPropArena wI.arena bt then (wI, pwCodeAlways)
    else if wI.arena.exprTag bt == etagSort then (wI, pwCodeNever)
    else if wI.arena.exprTag bt == etagForallE then (wI, wI.arena.exprPwCode bt)
    else
      let (wS0, btt0) := inferKhm inferFuel true wI bt
      let (wS, btt) :=
        if isSentinel32 btt0 && wS0.arena.exprHasLetProj bt then inferKhm inferFuel false wS0 bt
        else (wS0, btt0)
      if isSentinel32 btt then (wS, pwCodeOverflow)
      else
        let (wV, vLvl) := ensureSortKhm inferFuel wS btt
        if isSentinel32 vLvl then (wV, pwCodeOverflow)
        else (wV, wV.arena.lvlZeronessPwCode vLvl)

/-- Non-recursive `@[inline]` finish step for `etagApp` in `cfkAnnotateScratchGo`. -/
@[inline] def cfkAnnotAppFinish (annotEp : UInt32) (canMemo : Bool) (mKey e a0 a1 f' x' : UInt32)
    (w2 : ConIxWorker) (am2 : EpochMap32) : ConIxWorker × EpochMap32 × ExprId :=
  let (w3, res) :=
    if f' == a0 && x' == a1 then (w2, e)
    else w2.withMkApp f' x'
  if isSentinel32 res then (w3, am2, fallbackSentinel32)
  else (w3, if canMemo then am2.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am2, res)

/-- Non-recursive `@[inline]` finish step for `etagProj` in `cfkAnnotateScratchGo`. -/
@[inline] def cfkAnnotProjFinish (annotEp : UInt32) (canMemo : Bool) (mKey e a0 fIdx sub sub' : UInt32)
    (w1 : ConIxWorker) (am1 : EpochMap32) : ConIxWorker × EpochMap32 × ExprId :=
  let (w2, res) :=
    if sub' == sub then (w1, e)
    else w1.withMkProj a0 fIdx sub'
  if isSentinel32 res then (w2, am1, fallbackSentinel32)
  else (w2, if canMemo then am1.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am1, res)

/-- Non-recursive `@[inline]` binder-open + `wmInst1` helper for `forallE`/`lam`/`letE`.
On failure (`isSentinel32 bodyOpen`), leaves `fvars` closed back to `w1.fvars` depth! -/
@[inline] def cfkAnnotOpenBody (wmFuel : Nat) (w1 : ConIxWorker) (ty' body : ExprId)
    (domIsProp : Bool) : ConIxWorker × UInt32 × ExprId :=
  w1.withOpenBinderInst1 wmFuel ty' body domIsProp

/-- Non-recursive `@[inline]` finish step for `etagForallE` in `cfkAnnotateScratchGo`. -/
@[inline] def cfkAnnotForallEFinish (annotEp numLvls : UInt32) (inferFuel wmFuel : Nat)
    (canMemo : Bool) (mKey ty' fvId : UInt32) (w2 : ConIxWorker) (am2 : EpochMap32) (b' : ExprId) :
    ConIxWorker × EpochMap32 × ExprId :=
  if isSentinel32 b' then
    ({ w2 with fvars := w2.fvars.closeBinder }, am2, fallbackSentinel32)
  else
    let (w3, pw) := cfkAnnotForallEPw inferFuel w2 b'
    let w4 := { w3 with fvars := w3.fvars.closeBinder }
    if !pwCodeValid pw || !pwCodeParamsBounded pw numLvls then (w4, am2, fallbackSentinel32)
    else
      let (w5, res) := w4.withAbstractForallE fvId wmFuel ty' b' pw
      if isSentinel32 res then (w5, am2, fallbackSentinel32)
      else (w5, if canMemo then am2.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am2, res)

/-- Non-recursive `@[inline]` finish step for `etagLam` in `cfkAnnotateScratchGo`. -/
@[inline] def cfkAnnotLamFinish (annotEp numLvls : UInt32) (inferFuel wmFuel : Nat)
    (canMemo : Bool) (mKey ty' fvId : UInt32) (expectProp : Bool)
    (w2 : ConIxWorker) (am2 : EpochMap32) (b' : ExprId) :
    ConIxWorker × EpochMap32 × ExprId :=
  if isSentinel32 b' then
    ({ w2 with fvars := w2.fvars.closeBinder }, am2, fallbackSentinel32)
  else
    let (w3, pw) := cfkAnnotLamPw inferFuel w2 b' expectProp
    let w4 := { w3 with fvars := w3.fvars.closeBinder }
    if !pwCodeValid pw || !pwCodeParamsBounded pw numLvls then (w4, am2, fallbackSentinel32)
    else
      let (w5, res) := w4.withAbstractLam fvId wmFuel ty' b' pw
      if isSentinel32 res then (w5, am2, fallbackSentinel32)
      else (w5, if canMemo then am2.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am2, res)

/-- Non-recursive `@[inline]` finish step for `etagLetE` in `cfkAnnotateScratchGo`. -/
@[inline] def cfkAnnotLetEFinish (annotEp : UInt32) (wmFuel : Nat)
    (canMemo : Bool) (mKey ty' v' fvId : UInt32)
    (w3 : ConIxWorker) (am3 : EpochMap32) (b' : ExprId) :
    ConIxWorker × EpochMap32 × ExprId :=
  let w4 := { w3 with fvars := w3.fvars.closeBinder }
  if isSentinel32 b' then (w4, am3, fallbackSentinel32)
  else
    let (w5, res) := w4.withAbstractLetE fvId wmFuel ty' v' b'
    if isSentinel32 res then (w5, am3, fallbackSentinel32)
    else (w5, if canMemo then am3.insert mKey res (0 : UInt32) (0 : UInt32) annotEp else am3, res)

/-- Parameterized core of `cfkAnnotateScratchGo` (`inferFuel = 256, wmFuel = 1024` at runtime). -/
def cfkAnnotateScratchGoParam (inferFuel wmFuel : Nat) (annotEp maxScr numLvls : UInt32) :
    Nat → ConIxWorker → EpochMap32 → ExprId → Bool → ConIxWorker × EpochMap32 × ExprId
  | 0, w, am, _, _ => (w, am, fallbackSentinel32)
  | fuel + 1, w, am, e, expectProp =>
    if !isValidHandle32 e || w.arena.needsReset || u32Le maxScr w.arena.scratchExprs.exprCount then
      (w, am, fallbackSentinel32)
    else
      let t := w.arena.exprTag e
      if t == etagBVar || t == etagFVar || t == etagSort || isConstTag t || isNatTag t || t == etagStrLit then
        (w, am, e)
      else
        let canMemo := w.fvars.activeDepth == (0 : UInt32) && !w.arena.exprHasFVar e
        let mKey := (e &&& handleMagMask32) |||
          (if isScratchHandle e then (0x40000000 : UInt32) else (0 : UInt32)) |||
          (if expectProp then (0x80000000 : UInt32) else (0 : UInt32))
        let hit := if canMemo then am.getSessionRaw mKey annotEp else notFound32
        if hit != notFound32 then (w, am, hit)
        else
          let a0 := w.arena.exprArg0 e
          let a1 := w.arena.exprArg1 e
          if t == etagApp then
            let (w1, am1, f') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 expectProp
            if isSentinel32 f' then (w1, am1, fallbackSentinel32)
            else
              let (w2, am2, x') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 a1 (appArgIsProofSlot w1.arena f')
              if isSentinel32 x' then (w2, am2, fallbackSentinel32)
              else cfkAnnotAppFinish annotEp canMemo mKey e a0 a1 f' x' w2 am2
          else if t == etagProj then
            let fIdx := w.arena.extra0At a1
            let sub := w.arena.extra1At a1
            let (w1, am1, sub') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am sub false
            if isSentinel32 sub' then (w1, am1, fallbackSentinel32)
            else cfkAnnotProjFinish annotEp canMemo mKey e a0 fIdx sub sub' w1 am1
          else if t == etagForallE then
            let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
            if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
            else
              let (wO, fvId, bodyOpen) := cfkAnnotOpenBody wmFuel w1 ty' a1 (isTypeSortPropArena w1.arena ty')
              if isSentinel32 bodyOpen then (wO, am1, fallbackSentinel32)
              else
                let (w2, am2, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen false
                cfkAnnotForallEFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId w2 am2 b'
          else if t == etagLam then
            let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
            if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
            else
              let (wO, fvId, bodyOpen) := cfkAnnotOpenBody wmFuel w1 ty' a1 (isTypeSortPropArena w1.arena ty')
              if isSentinel32 bodyOpen then (wO, am1, fallbackSentinel32)
              else
                let (w2, am2, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am1 bodyOpen expectProp
                cfkAnnotLamFinish annotEp numLvls inferFuel wmFuel canMemo mKey ty' fvId expectProp w2 am2 b'
          else if t == etagLetE then
            let v0 := w.arena.extra0At a1
            let b0 := w.arena.extra1At a1
            let (w1, am1, ty') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w am a0 false
            if isSentinel32 ty' then (w1, am1, fallbackSentinel32)
            else
              let domIsProp := isTypeSortPropArena w1.arena ty'
              let (w2, am2, v') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel w1 am1 v0 domIsProp
              if isSentinel32 v' then (w2, am2, fallbackSentinel32)
              else
                let (wO, fvId, bOpen) := cfkAnnotOpenBody wmFuel w2 ty' b0 domIsProp
                if isSentinel32 bOpen then (wO, am2, fallbackSentinel32)
                else
                  let (w3, am3, b') := cfkAnnotateScratchGoParam inferFuel wmFuel annotEp maxScr numLvls fuel wO am2 bOpen expectProp
                  cfkAnnotLetEFinish annotEp wmFuel canMemo mKey ty' v' fvId w3 am3 b'
          else (w, am, e)

/-- Exact `pwCode` annotator over `ConIxWorker` for unannotated `.thm` bodies (`valPreAnn = false`).
Uses O(1) syntactic fast-paths (`expectProp`, `isProofFastExpr`, `isTypeSortPropArena`, `etagSort`,
`etagLam`/`etagForallE` chain rules) and falls back to `inferKhm .io` + `ensureSortKhm` ONLY on
genuinely ambiguous binders, memoized in `am : EpochMap32` when `activeDepth == 0` & `!expectProp`.
Purely produces an untrusted candidate `valId'` which `checkValTaskFast` then certifies in full! -/
@[inline] def cfkAnnotateScratchGo (annotEp maxScr numLvls : UInt32)
    (fuel : Nat) (w : ConIxWorker) (am : EpochMap32) (e : ExprId) (expectProp : Bool) :
    ConIxWorker × EpochMap32 × ExprId :=
  cfkAnnotateScratchGoParam 256 1024 annotEp maxScr numLvls fuel w am e expectProp

/-! ## Top-Level Accept-Only `modeCfk1` Task Accelerator (`checkCfkValTaskFast`) -/

@[noinline] def getScratchExprCount (a : ConIxArena) : UInt32 :=
  a.scratchExprs.exprCount

@[noinline] def getScratchExprCap (a : ConIxArena) : UInt32 :=
  a.scratchExprs.exprCap

@[inline] def cfkEagerNatSuccStep (ctx : FinalHEnv .anon) (tLim fuelNS : Nat)
    (w0 : ConIxWorker) (km0a : CfkKeyMap) (nuc0a : ConstId) (enm0a : HExprScratchMemo) :
    ConIxWorker × CfkKeyMap × ConstId × HExprScratchMemo :=
  let hadNatSucc := cmetaKind (w0.arena.env.consts.meta0At cidNatSucc) != ckindEmpty
  if !hadNatSucc && km0a.getRaw (.role .natSucc) == notFound32 && ctx.hasAt tLim (.role .natSucc) then
    let ar0 := w0.arena; let wm0 := w0.wm; let fv0 := w0.fvars
    let wcc0 := w0.whnfCoreC; let wc0 := w0.whnfC; let rwc0 := w0.rawWhnfC; let dc0 := w0.deltaC
    let ic0 := w0.instC; let inf0 := w0.inferC; let iio0 := w0.inferIOC; let deq0 := w0.defeqC
    let dfc0 := w0.defeqFailC; let ll0 := w0.lvlLeqC
    let ep0 := w0.curEpoch; let te0 := w0.taskEpoch; let tl0 := w0.taskLimit; let tc0 := w0.taskCaps; let mrl0 := w0.maxReadLim
    let ⟨ebS, slS, seS⟩ := ar0
    let (_, envS, kmS, nucS, enmS, _) :=
      cfkMirrorConst ctx tLim (fuelNS + 1) (.role .natSucc) ebS.get km0a nuc0a enm0a
    let hasNS := cmetaKind (envS.consts.meta0At cidNatSucc) != ckindEmpty
    let wTmp : ConIxWorker := ⟨⟨ConIxEnvBox.wrap envS, slS, seS⟩, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
    let wFin := if hasNS then wTmp.resetSession else wTmp
    (wFin, kmS, nucS, enmS)
  else (w0, km0a, nuc0a, enm0a)

@[inline] def cfkBeginWithReset (w0a : ConIxWorker) (lim32 capsSnap : UInt32) : ConIxWorker :=
  w0a.resetSession.beginTask lim32 capsSnap

@[inline] def cfkBumpValMemo (em2 : HExprScratchMemo) (am0 : EpochMap32) (mEp : UInt32) :
    HExprScratchMemo × EpochMap32 × UInt32 :=
  let (e', wr) := nextEpoch mEp
  (if wr then em2.clearStamps else em2, if wr then am0.clearStamps else am0, e')

/-- Parameterized core of `checkCfkValTaskFast` (inlined identically at `63 / 4096 / 512`). -/
@[inline] def checkCfkValTaskFastParam (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (st : CfkArenaState) (isThm checkValEq preAnn valPreAnn : Bool)
    (tLim : Nat) (hN hS hP : Bool) (tNatOpCount : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr .anon)
    (fastFuel fuelNS fuelT fuelA : Nat) : CfkArenaState × UInt32 :=
  if !natListNodupFO lps || !Nat.blt lps.length 65536 || !preAnn || !hexprEqFO tyH expectedTyH || !Nat.blt tLim 0x100000000 then
    (st, fallbackVerdict32)
  else if checkValEq && (!valPreAnn || !hexprEqFO valH expectedValH) then
    (st, fallbackVerdict32)
  else if !Nat.beq (hMetaBVarRaw tyH.metaW).toNat 0 || !Nat.beq (hMetaFVarRaw tyH.metaW).toNat 0 ||
          !Nat.beq (hMetaBVarRaw valH.metaW).toNat 0 || !Nat.beq (hMetaFVarRaw valH.metaW).toNat 0 then
    (st, fallbackVerdict32)
  else
    let lim32 := UInt32.ofNat tLim
    let ⟨w0, km0a, nuc0a, em0, enm0a, am0, mEp⟩ := st.bumpMemoEpoch
    let (w0a, km0, nuc0, enm0) := cfkEagerNatSuccStep ctx tLim fuelNS w0 km0a nuc0a enm0a
    let effHN := hN && w0a.arena.env.consts.isVisibleAt cidNatSucc lim32
    let capsSnap := computeCfkCapsSnap ctx envNatOpCount tLim effHN hS hP tNatOpCount
    let w1 := cfkBeginWithReset w0a lim32 capsSnap
    let ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩ := w1
    let scrStart := getScratchExprCount ar1
    let (okTy, ar2, km2, nuc2, em2, enm2, tyId) :=
      cfkTranslateToScratchGo ctx tLim lps false false ep1 mEp fuelT tyH false (0 : UInt64) (0 : UInt64) ar1 km0 nuc0 em0 enm0
    if !okTy then
      (⟨⟨ar2, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩, km2, nuc2, em2, enm2, am0, mEp⟩,
       fallbackVerdict32)
    else
      let (em2', am2', mEp2) := cfkBumpValMemo em2 am0 mEp
      let (okVal, ar3, km3, nuc3, em3, enm3, valId) :=
        cfkTranslateToScratchGo ctx tLim lps (!valPreAnn) false ep1 mEp2 fuelT valH isThm (0 : UInt64) (0 : UInt64) ar2 km2 nuc2 em2' enm2
      let valNodes := getScratchExprCount ar3 - scrStart
      let ar3NeedsReset := ar3.needsReset
      let fv1NeedsReset := fv1.needsReset
      let w3 : ConIxWorker := ⟨ar3, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
      if !okVal then
        (⟨w3, km3, nuc3, em3, enm3, am2', mEp2⟩, fallbackVerdict32)
      else if ar3NeedsReset || fv1NeedsReset then
        (⟨w3, km3, nuc3, em3, enm3, am2', mEp2⟩, fallbackVerdict32)
      else
        let (w4, v) := checkValTaskFast w3 lim32 capsSnap isThm tyId valId fastFuel
        if v == acceptVerdict32 then
          (⟨w4, km3, nuc3, em3, enm3, am2', mEp2⟩, acceptVerdict32)
        else if isThm && !valPreAnn && u32Lt valNodes (32768 : UInt32) && !w4.arena.needsReset && !w4.fvars.needsReset then
          let annBudget := getScratchExprCount w4.arena + (65536 : UInt32)
          let (w5, am5, valAnn) := cfkAnnotateScratchGo mEp2 annBudget (UInt32.ofNat lps.length) fuelA w4 am2' valId true
          if isSentinel32 valAnn || w5.arena.needsReset || w5.fvars.needsReset then
            (⟨w5, km3, nuc3, em3, enm3, am5, mEp2⟩, fallbackVerdict32)
          else
            let (w6, v2) := checkValTaskFast w5 lim32 capsSnap true tyId valAnn fastFuel
            (⟨w6, km3, nuc3, em3, enm3, am5, mEp2⟩, v2)
        else
          (⟨w4, km3, nuc3, em3, enm3, am2', mEp2⟩, fallbackVerdict32)

/-- Accept-only `ConIx-KHM` fast path for one `modeCfk1` `HDeclTask.valTask`.
Returns `(st', acceptVerdict32)` ONLY on 100% sound verification, else `(st', fallbackVerdict32)`
so `ABI.lean` delegates cleanly to verified `checkHDeclPairCachedExpected`! -/
def checkCfkValTaskFast (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (st : CfkArenaState) (isThm checkValEq preAnn valPreAnn : Bool)
    (tLim : Nat) (hN hS hP : Bool) (tNatOpCount : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr .anon)
    (fastFuel : Nat) : CfkArenaState × UInt32 :=
  checkCfkValTaskFastParam ctx envNatOpCount st isThm checkValEq preAnn valPreAnn
    tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel 63 4096 512

end Ix.ConIx
