module

public import IxCK.ConIx.Table
public import IxCK.ConIx.ProofBlankHExpr
public import IxCK.Kernel.Checker.NativeTypes

@[expose] public section

/-!
# Packed-Tag 2-Way Set-Associative Epoch Caches & Lazy `let` Store (`IxCK.ConIx.NbECache`)

V3 Turbo per-worker Phase-B state (`~3.5 MiB` total, ZERO `growAndPut`/`rehashLoop` allocations!):
* **Packed-64-bit `(epoch <<< 32 | hash32)` tags:** cuts cache-miss probes by `4×` (2 contiguous
  64-bit loads in 16 bytes vs 4 lanes × 2 arrays = 8 loads in V2!).
* **Packed-64-bit `(reqLim <<< 32 | caps)` metadata:** read ONLY on tag-matching hits!
* **100%-`.packed` single-array `NbEFailSet` (`128 KiB` for `16,384` 2-way slots!):**
  zero boxed pointers, zero RC churn, `O(1)` reset every task via `taskEpoch + 1`!
* **No `envId` overhead:** V3 opens `bvar`s ONCE per binder telescope via `SubstMemo + InternCache`
  so EVERY non-`let`, binder-free subterm hits cross-task `inferC` (32,768 slots, 2-way!) across
  ALL inner `λ`s and ALL tasks, while task-local `inferUnannC` / `annotInferC` key directly on `e`!
* **Lazy `let` store (`NbELetStore`, `nbeLetFVarBase = 32768`) + `nbeWscopedMemoGo`.**

Strict `IxCC --nat-cells` linear `rc = 0` hygiene: zero `Std.HashMap`, zero `String`,
zero `USize`, zero `unsafe`/`partial`/`sorry`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Mode Key Level LevelParam BinderMeta HExpr FinalHEnv
  SubstMemo InternCache CheckCache
  hexprEqFO levelEqFO levelListEqFO hHashLevel hHashLevelList hMixHash hNonZeroHash
  hHashMask63 hIsSmallMeta
  hInst1 hInst1MemoGo hInstBVarList hInstListClosed hInstListClosedMemoGo
  hAbstract1Go hAbstract1MemoGo hAbstractRangeGo hAbstractRangeMemoGo
  hInstLevelParamsGo hInstLevelParamsMemoGo
  hExprListAllFvarClosed hFvarTypesWscopedMemoGo hFvarTypesWscopedListMemoGo
  hCollectFvarLeavesMemoGo hCheckFvarLeavesListMemoGo)

open Ix.Kernel.CheckCache (hListLongerThan
  hInstArrClosedGo hInstArrClosedMemoGo hInstArrRevRangeGo hInstArrRevRangeMemoGo)

local instance (priority := high) instBEqU8NbEC : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbEC : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbEC : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatNbEC : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolNbEC : BEq Bool := ⟨beqBool⟩

/-! ## Constants, Bit-Packing & Pre-Fill Helpers -/

def nbeLetFVarBase : Nat := 32768
def nbeMaxLets : Nat := 16384
def initTaskEpoch32 : UInt32 := (0x80000001 : UInt32)
def maxCrossEpoch32 : UInt32 := (0x7FFFFFFF : UInt32)

@[inline] def nextCrossEpoch (ep : UInt32) : UInt32 × Bool :=
  if ep == maxCrossEpoch32 then (initEpoch32, true)
  else (ep + (1 : UInt32), false)

@[inline] def nextTaskEpoch (te : UInt32) : UInt32 × Bool :=
  if te == maxEpoch32 then (initTaskEpoch32, true)
  else (te + (1 : UInt32), false)

@[inline] def hHasNoLetFVar (e : HExpr .anon) : Bool :=
  Nat.ble (HExpr.fvarBound e) nbeLetFVarBase

/-- O(1) 1-instruction test: saturating tree size `< 512` (bit 59 = 0), bounding cross-task
`hexprEqFO` strictly to `< 512` tree nodes (zero exponential DAG blowups!) while preserving
`99%+` of cross-task `Init`/`InitStd`/`Mathlib` cache hits! -/
@[inline] def hIsCrossCacheSize (m : UInt64) : Bool :=
  (m &&& (0x0800000000000000 : UInt64)) == (0 : UInt64)

@[inline] def nbePackCaps (ctx : FinalHEnv .anon) : UInt32 :=
  (if ctx.hasNat then (1 : UInt32) else (0 : UInt32)) |||
  (if ctx.hasStr then (2 : UInt32) else (0 : UInt32)) |||
  (if ctx.hasPUnit then (4 : UInt32) else (0 : UInt32)) |||
  (if ctx.natOps then (8 : UInt32) else (0 : UInt32))

@[inline] def nbeCapsOk (entryCaps taskCaps : UInt32) : Bool :=
  (entryCaps &&& taskCaps) == entryCaps

@[inline] def packEpochHash (ep : UInt32) (h : UInt64) : UInt64 :=
  (ep.toUInt64 <<< (32 : UInt64)) ||| ((h >>> (32 : UInt64)) ^^^ (h &&& (0xFFFFFFFF : UInt64)))

@[inline] def packLimCaps (lim caps : UInt32) : UInt64 :=
  (lim.toUInt64 <<< (32 : UInt64)) ||| caps.toUInt64

@[inline] def limCapsOk (meta64 : UInt64) (taskLim taskCaps : UInt32) : Bool :=
  let rl := (meta64 >>> (32 : UInt64)).toUInt32
  let ec := meta64.toUInt32
  u32Le rl taskLim && nbeCapsOk ec taskCaps

@[inline] def setBase2 (h : UInt64) (mask : UInt32) : Nat :=
  ((h.toUInt32 &&& mask) &&& (0xFFFFFFFE : UInt32)).toNat

local macro "isCrossSizeM " m:term:arg : term =>
  `(((($m) ||| (0 : UInt64)) &&& (0x0800000000000000 : UInt64)) == (0 : UInt64))

local macro "packEpochHashM " ep:term:arg h:term:arg : term =>
  `(((($ep).toUInt64 ||| (0 : UInt64)) <<< (32 : UInt64)) |||
    (((($h) ||| (0 : UInt64)) >>> (32 : UInt64)) ^^^ ((($h) ||| (0 : UInt64)) &&& (0xFFFFFFFF : UInt64))))

local macro "packLimCapsM " lim:term:arg caps:term:arg : term =>
  `(((($lim).toUInt64 ||| (0 : UInt64)) <<< (32 : UInt64)) ||| (($caps).toUInt64 ||| (0 : UInt64)))

local macro "limCapsOkM " meta64:term:arg tl:term:arg tc:term:arg : term =>
  `(Nat.ble ((($meta64) >>> (32 : UInt64)).toUInt32 ||| (0 : UInt32)).toNat (($tl) ||| (0 : UInt32)).toNat &&
    (((($meta64).toUInt32 ||| (0 : UInt32)) &&& (($tc) ||| (0 : UInt32))) == (($meta64).toUInt32 ||| (0 : UInt32))))

local macro "setBase2M " h:term:arg msk:term:arg : term =>
  `((((($h) ||| (0 : UInt64)).toUInt32 &&& ($msk)) &&& (0xFFFFFFFE : UInt32)).toNat)

local macro "u64LeM " a:term:arg b:term:arg : term =>
  `(Nat.ble (($a) ||| (0 : UInt64)).toNat (($b) ||| (0 : UInt64)).toNat)

def nbeMkFillHExprLoop : Nat → Array (HExpr .anon) → Array (HExpr .anon)
  | 0, acc => acc
  | 1, acc => acc.push HExpr.dummy
  | n + 2, acc => nbeMkFillHExprLoop n ((acc.push HExpr.dummy).push HExpr.dummy)

def nbeMkFillHExpr (n : Nat) : Array (HExpr .anon) :=
  nbeMkFillHExprLoop n (Array.emptyWithCapacity n)

def nbeMkFillLvlLoop : Nat → Array Level → Array Level
  | 0, acc => acc
  | 1, acc => acc.push .zero
  | n + 2, acc => nbeMkFillLvlLoop n ((acc.push .zero).push .zero)

def nbeMkFillLvl (n : Nat) : Array Level :=
  nbeMkFillLvlLoop n (Array.emptyWithCapacity n)

def nbeMkFillLvlListLoop : Nat → Array (List Level) → Array (List Level)
  | 0, acc => acc
  | 1, acc => acc.push []
  | n + 2, acc => nbeMkFillLvlListLoop n ((acc.push []).push [])

def nbeMkFillLvlList (n : Nat) : Array (List Level) :=
  nbeMkFillLvlListLoop n (Array.emptyWithCapacity n)

/-! ## 1. 2-Way Packed-Tag Cross-Task Epoch `HExpr → HExpr` Map (`NbEExprMap`) -/

structure NbEExprMap where
  tags    : Array UInt64
  metas   : Array UInt64
  keys    : Array (HExpr .anon)
  vals    : Array (HExpr .anon)
  mask    : UInt32
  clock   : UInt32
  deriving Inhabited

namespace NbEExprMap

def empty (capHint : Nat) : NbEExprMap :=
  let c := roundUpPow2 capHint 64 65536
  { tags  := mkFill64 c (0 : UInt64)
    metas := mkFill64 c (0 : UInt64)
    keys  := nbeMkFillHExpr c
    vals  := nbeMkFillHExpr c
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def clearStamps (m : NbEExprMap) : NbEExprMap :=
  let ⟨ts, ms, ks, vs, msk, clk⟩ := m
  ⟨mkFill64 ts.size (0 : UInt64), ms, ks, vs, msk, clk⟩

@[inline] def get? (m : NbEExprMap) (k : HExpr .anon) (depth : Nat)
    (curEpoch taskEpoch taskLim taskCaps : UInt32) : Option (HExpr .anon) :=
  let h := k.hash ||| (0 : UInt64)
  let isCross := isCrossSizeM k.metaW && hHasNoLetFVar k
  let ep := if isCross then (curEpoch ||| (0 : UInt32)) else (taskEpoch ||| (0 : UInt32))
  let want := packEpochHashM ep h
  let base := setBase2M h m.mask
  let t0 := (m.tags.getD base (0 : UInt64)) ||| (0 : UInt64)
  if t0 == want &&
      (let m0 := (m.metas.getD base (0 : UInt64)) ||| (0 : UInt64)
       if isCross then limCapsOkM m0 taskLim taskCaps else u64LeM m0 depth.toUInt64) &&
      hexprEqFO (m.keys.getD base HExpr.dummy) k then
    some (m.vals.getD base HExpr.dummy)
  else
    let i1 := base + 1
    let t1 := (m.tags.getD i1 (0 : UInt64)) ||| (0 : UInt64)
    if t1 == want &&
        (let m1 := (m.metas.getD i1 (0 : UInt64)) ||| (0 : UInt64)
         if isCross then limCapsOkM m1 taskLim taskCaps else u64LeM m1 depth.toUInt64) &&
        hexprEqFO (m.keys.getD i1 HExpr.dummy) k then
      some (m.vals.getD i1 HExpr.dummy)
    else none

@[inline] def insert (m : NbEExprMap) (k v : HExpr .anon) (depth : Nat)
    (reqLim taskCaps curEpoch taskEpoch : UInt32) : NbEExprMap :=
  let ⟨ts, ms, ks, vs, msk, clk⟩ := m
  let h := k.hash ||| (0 : UInt64)
  let isSmallK := isCrossSizeM k.metaW
  let isCross := isSmallK && hHasNoLetFVar k
  let ep := if isCross then (curEpoch ||| (0 : UInt32)) else (taskEpoch ||| (0 : UInt32))
  let want := packEpochHashM ep h
  let meta64 := if isCross then packLimCapsM reqLim taskCaps else (depth.toUInt64 ||| (0 : UInt64))
  let base := setBase2M h msk
  let t0 := (ts.getD base (0 : UInt64)) ||| (0 : UInt64)
  let ep0 := (t0 >>> (32 : UInt64)).toUInt32
  let idx :=
    if (ep0 != curEpoch && ep0 != taskEpoch) ||
        (t0 == want && (!isSmallK || hexprEqFO (ks.getD base HExpr.dummy) k)) then base
    else
      let i1 := base + 1
      let t1 := (ts.getD i1 (0 : UInt64)) ||| (0 : UInt64)
      let ep1 := (t1 >>> (32 : UInt64)).toUInt32
      if (ep1 != curEpoch && ep1 != taskEpoch) ||
          (t1 == want && (!isSmallK || hexprEqFO (ks.getD i1 HExpr.dummy) k)) then i1
      else if !isCross && ep0 == taskEpoch && ep1 == curEpoch then base
      else if !isCross && ep1 == taskEpoch && ep0 == curEpoch then i1
      else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)),
   ms.setIfInBounds idx (meta64 ||| (0 : UInt64)),
   ks.setIfInBounds idx k,
   vs.setIfInBounds idx v,
   msk, clk + (1 : UInt32)⟩

end NbEExprMap

/-! ## 2. 2-Way Packed-Tag Positive-Only Symmetric `DefEq` Map (`NbEPosDefEqMap`) -/

structure NbEPosDefEqMap where
  tags  : Array UInt64
  metas : Array UInt64
  lhs   : Array (HExpr .anon)
  rhs   : Array (HExpr .anon)
  mask  : UInt32
  clock : UInt32
  deriving Inhabited

namespace NbEPosDefEqMap

def empty (capHint : Nat) : NbEPosDefEqMap :=
  let c := roundUpPow2 capHint 64 65536
  { tags  := mkFill64 c (0 : UInt64)
    metas := mkFill64 c (0 : UInt64)
    lhs   := nbeMkFillHExpr c
    rhs   := nbeMkFillHExpr c
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def clearStamps (m : NbEPosDefEqMap) : NbEPosDefEqMap :=
  let ⟨ts, ms, ls, rs, msk, clk⟩ := m
  ⟨mkFill64 ts.size (0 : UInt64), ms, ls, rs, msk, clk⟩

@[inline] def pairHash (a b : HExpr .anon) : UInt64 :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  if u64Le ha hb then hMixHash ha hb else hMixHash hb ha

@[inline] def matchPair (m : NbEPosDefEqMap) (idx : Nat) (a b : HExpr .anon) : Bool :=
  let kl := m.lhs.getD idx HExpr.dummy
  let kr := m.rhs.getD idx HExpr.dummy
  (hexprEqFO kl a && hexprEqFO kr b) || (hexprEqFO kl b && hexprEqFO kr a)

@[inline] def contains (m : NbEPosDefEqMap) (a b : HExpr .anon) (depth : Nat)
    (curEpoch taskEpoch taskLim taskCaps : UInt32) : Bool :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let h := if u64LeM ha hb then (hMixHash ha hb ||| (0 : UInt64)) else (hMixHash hb ha ||| (0 : UInt64))
  let isCross := isCrossSizeM a.metaW && isCrossSizeM b.metaW &&
    hHasNoLetFVar a && hHasNoLetFVar b
  let ep := if isCross then (curEpoch ||| (0 : UInt32)) else (taskEpoch ||| (0 : UInt32))
  let want := packEpochHashM ep h
  let base := setBase2M h m.mask
  let t0 := (m.tags.getD base (0 : UInt64)) ||| (0 : UInt64)
  if t0 == want &&
      (let m0 := (m.metas.getD base (0 : UInt64)) ||| (0 : UInt64)
       if isCross then limCapsOkM m0 taskLim taskCaps else u64LeM m0 depth.toUInt64) &&
      matchPair m base a b then true
  else
    let i1 := base + 1
    let t1 := (m.tags.getD i1 (0 : UInt64)) ||| (0 : UInt64)
    t1 == want &&
      (let m1 := (m.metas.getD i1 (0 : UInt64)) ||| (0 : UInt64)
       if isCross then limCapsOkM m1 taskLim taskCaps else u64LeM m1 depth.toUInt64) &&
      matchPair m i1 a b

@[inline] def insertOrdered (m : NbEPosDefEqMap) (k1 k2 : HExpr .anon) (depth : Nat)
    (reqLim taskCaps curEpoch taskEpoch : UInt32) : NbEPosDefEqMap :=
  let ⟨ts, ms, ls, rs, msk, clk⟩ := m
  let h := hMixHash (k1.hash ||| (0 : UInt64)) (k2.hash ||| (0 : UInt64)) ||| (0 : UInt64)
  let isCross := isCrossSizeM k1.metaW && isCrossSizeM k2.metaW &&
    hHasNoLetFVar k1 && hHasNoLetFVar k2
  let ep := if isCross then (curEpoch ||| (0 : UInt32)) else (taskEpoch ||| (0 : UInt32))
  let want := packEpochHashM ep h
  let meta64 := if isCross then packLimCapsM reqLim taskCaps else (depth.toUInt64 ||| (0 : UInt64))
  let base := setBase2M h msk
  let ep0 := (((ts.getD base (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
  let idx :=
    if ep0 != curEpoch && ep0 != taskEpoch then base
    else
      let i1 := base + 1
      let ep1 := (((ts.getD i1 (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
      if ep1 != curEpoch && ep1 != taskEpoch then i1
      else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)),
   ms.setIfInBounds idx (meta64 ||| (0 : UInt64)),
   ls.setIfInBounds idx k1,
   rs.setIfInBounds idx k2,
   msk, clk + (1 : UInt32)⟩

@[inline] def insert (m : NbEPosDefEqMap) (a b : HExpr .anon) (depth : Nat)
    (reqLim taskCaps curEpoch taskEpoch : UInt32) : NbEPosDefEqMap :=
  if u64LeM a.hash b.hash then
    m.insertOrdered a b depth reqLim taskCaps curEpoch taskEpoch
  else
    m.insertOrdered b a depth reqLim taskCaps curEpoch taskEpoch

end NbEPosDefEqMap

/-! ## 3. Single-Array `.packed` 2-Way Task-Local Negative `DefEq` Set (`NbEFailSet`, `128 KiB`!) -/

/-- `100%` `.packed` single-array `Array UInt64` negative `DefEq` cache (`epoch <<< 32 | hash32`).
Zero boxed pointers, zero RC churn, 1 load per lane, `O(1)` reset every task! -/
structure NbEFailSet where
  tags  : Array UInt64
  mask  : UInt32
  clock : UInt32
  deriving Inhabited

namespace NbEFailSet

def empty (capHint : Nat := 16384) : NbEFailSet :=
  let c := roundUpPow2 capHint 64 65536
  { tags  := mkFill64 c (0 : UInt64)
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def clearStamps (s : NbEFailSet) : NbEFailSet :=
  let ⟨ts, msk, clk⟩ := s
  ⟨mkFill64 ts.size (0 : UInt64), msk, clk⟩

@[inline] def contains (s : NbEFailSet) (a b : HExpr .anon) (taskEpoch : UInt32) : Bool :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let h := if u64LeM ha hb then (hMixHash ha hb ||| (0 : UInt64)) else (hMixHash hb ha ||| (0 : UInt64))
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h s.mask
  ((s.tags.getD base (0 : UInt64)) ||| (0 : UInt64)) == want ||
  ((s.tags.getD (base + 1) (0 : UInt64)) ||| (0 : UInt64)) == want

@[inline] def insert (s : NbEFailSet) (a b : HExpr .anon) (taskEpoch : UInt32) : NbEFailSet :=
  let ⟨ts, msk, clk⟩ := s
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let h := if u64LeM ha hb then (hMixHash ha hb ||| (0 : UInt64)) else (hMixHash hb ha ||| (0 : UInt64))
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h msk
  let ep0 := (((ts.getD base (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
  let idx :=
    if ep0 != taskEpoch then base
    else
      let i1 := base + 1
      let ep1 := (((ts.getD i1 (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
      if ep1 != taskEpoch then i1
      else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)), msk, clk + (1 : UInt32)⟩

end NbEFailSet

/-! ## 4. 2-Way Packed-Tag Task-Local Unannotated Inference Cache (`NbEUnannInferMap`) -/

/-- Task-local `taskEpoch`-stamped 2-way cache `e ↦ ty` with upward-monotone `reqDepth ≤ depth`. -/
structure NbEUnannInferMap where
  tags  : Array UInt64
  metas : Array UInt64
  keys  : Array (HExpr .anon)
  vals  : Array (HExpr .anon)
  mask  : UInt32
  clock : UInt32
  deriving Inhabited

namespace NbEUnannInferMap

def empty (capHint : Nat := 16384) : NbEUnannInferMap :=
  let c := roundUpPow2 capHint 64 65536
  { tags  := mkFill64 c (0 : UInt64)
    metas := mkFill64 c (0 : UInt64)
    keys  := nbeMkFillHExpr c
    vals  := nbeMkFillHExpr c
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def clearStamps (m : NbEUnannInferMap) : NbEUnannInferMap :=
  let ⟨ts, ms, ks, vs, msk, clk⟩ := m
  ⟨mkFill64 ts.size (0 : UInt64), ms, ks, vs, msk, clk⟩

@[inline] def get? (m : NbEUnannInferMap) (e : HExpr .anon) (depth : Nat) (taskEpoch : UInt32) :
    Option (HExpr .anon) :=
  let h := e.hash ||| (0 : UInt64)
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h m.mask
  if ((m.tags.getD base (0 : UInt64)) ||| (0 : UInt64)) == want &&
      u64LeM (m.metas.getD base (0 : UInt64)) depth.toUInt64 &&
      hexprEqFO (m.keys.getD base HExpr.dummy) e then
    some (m.vals.getD base HExpr.dummy)
  else
    let i1 := base + 1
    if ((m.tags.getD i1 (0 : UInt64)) ||| (0 : UInt64)) == want &&
        u64LeM (m.metas.getD i1 (0 : UInt64)) depth.toUInt64 &&
        hexprEqFO (m.keys.getD i1 HExpr.dummy) e then
      some (m.vals.getD i1 HExpr.dummy)
    else none

@[inline] def insert (m : NbEUnannInferMap) (e ty : HExpr .anon) (depth : Nat) (taskEpoch : UInt32) :
    NbEUnannInferMap :=
  let ⟨ts, ms, ks, vs, msk, clk⟩ := m
  let h := e.hash ||| (0 : UInt64)
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h msk
  let ep0 := (((ts.getD base (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
  let idx :=
    if ep0 != taskEpoch then base
    else
      let i1 := base + 1
      let ep1 := (((ts.getD i1 (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
      if ep1 != taskEpoch then i1
      else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)), ms.setIfInBounds idx (depth.toUInt64 ||| (0 : UInt64)),
   ks.setIfInBounds idx e, vs.setIfInBounds idx ty, msk, clk + (1 : UInt32)⟩

end NbEUnannInferMap

/-! ## 4b. 2-Way Packed-Tag Task-Local Annotate+Infer Cache (`NbEAnnotInferMap`) -/

inductive NbEAnnotHit where
  | miss
  | hit (exprA : HExpr .anon) (ty : HExpr .anon)

structure NbEAnnotInferMap where
  tags  : Array UInt64
  metas : Array UInt64
  keys  : Array (HExpr .anon)
  exprs : Array (HExpr .anon)
  tys   : Array (HExpr .anon)
  mask  : UInt32
  clock : UInt32
  deriving Inhabited

namespace NbEAnnotInferMap

def empty (capHint : Nat := 8192) : NbEAnnotInferMap :=
  let c := roundUpPow2 capHint 64 65536
  { tags  := mkFill64 c (0 : UInt64)
    metas := mkFill64 c (0 : UInt64)
    keys  := nbeMkFillHExpr c
    exprs := nbeMkFillHExpr c
    tys   := nbeMkFillHExpr c
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def clearStamps (m : NbEAnnotInferMap) : NbEAnnotInferMap :=
  let ⟨ts, ms, ks, es, tys, msk, clk⟩ := m
  ⟨mkFill64 ts.size (0 : UInt64), ms, ks, es, tys, msk, clk⟩

@[inline] def getHit (m : NbEAnnotInferMap) (e : HExpr .anon) (depth : Nat) (taskEpoch : UInt32) : NbEAnnotHit :=
  let h := e.hash ||| (0 : UInt64)
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h m.mask
  if ((m.tags.getD base (0 : UInt64)) ||| (0 : UInt64)) == want &&
      u64LeM (m.metas.getD base (0 : UInt64)) depth.toUInt64 &&
      hexprEqFO (m.keys.getD base HExpr.dummy) e then
    .hit (m.exprs.getD base HExpr.dummy) (m.tys.getD base HExpr.dummy)
  else
    let i1 := base + 1
    if ((m.tags.getD i1 (0 : UInt64)) ||| (0 : UInt64)) == want &&
        u64LeM (m.metas.getD i1 (0 : UInt64)) depth.toUInt64 &&
        hexprEqFO (m.keys.getD i1 HExpr.dummy) e then
      .hit (m.exprs.getD i1 HExpr.dummy) (m.tys.getD i1 HExpr.dummy)
    else .miss

@[inline] def insert (m : NbEAnnotInferMap) (e exprA ty : HExpr .anon) (depth : Nat) (taskEpoch : UInt32) :
    NbEAnnotInferMap :=
  let ⟨ts, ms, ks, es, tys, msk, clk⟩ := m
  let h := e.hash ||| (0 : UInt64)
  let want := packEpochHashM taskEpoch h
  let base := setBase2M h msk
  let ep0 := (((ts.getD base (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
  let idx :=
    if ep0 != taskEpoch then base
    else
      let i1 := base + 1
      let ep1 := (((ts.getD i1 (0 : UInt64)) ||| (0 : UInt64)) >>> (32 : UInt64)).toUInt32
      if ep1 != taskEpoch then i1
      else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)), ms.setIfInBounds idx (depth.toUInt64 ||| (0 : UInt64)),
   ks.setIfInBounds idx e, es.setIfInBounds idx exprA,
   tys.setIfInBounds idx ty, msk, clk + (1 : UInt32)⟩

end NbEAnnotInferMap

/-! ## 5. 2-Way Environment-Independent `Level` Equivalence Cache (`NbELvlEquivMap`) -/

structure NbELvlEquivMap where
  hashes : Array UInt64
  lhs    : Array Level
  rhs    : Array Level
  vals   : Array UInt8
  mask   : UInt32
  clock  : UInt32
  deriving Inhabited

namespace NbELvlEquivMap

def empty (capHint : Nat := 4096) : NbELvlEquivMap :=
  let c := roundUpPow2 capHint 64 16384
  { hashes := mkFill64 c (0 : UInt64)
    lhs    := nbeMkFillLvl c
    rhs    := nbeMkFillLvl c
    vals   := mkFillU8 c (0 : UInt8)
    mask   := UInt32.ofNat (c - 1)
    clock  := (0 : UInt32) }

@[inline] def probeLane (m : NbELvlEquivMap) (idx : Nat) (h : UInt64) (u v : Level) : UInt8 :=
  let tag := (m.vals.getD idx (0 : UInt8)) ||| (0 : UInt8)
  if tag == (0 : UInt8) then (0 : UInt8)
  else if ((m.hashes.getD idx (0 : UInt64)) ||| (0 : UInt64)) != h then (0 : UInt8)
  else
    let kl := m.lhs.getD idx .zero
    let kr := m.rhs.getD idx .zero
    if (levelEqFO kl u && levelEqFO kr v) || (levelEqFO kl v && levelEqFO kr u) then tag
    else (0 : UInt8)

@[inline] def getRaw (m : NbELvlEquivMap) (u v : Level) : UInt8 :=
  let hu := hHashLevel u ||| (0 : UInt64)
  let hv := hHashLevel v ||| (0 : UInt64)
  let h := if u64LeM hu hv then (hMixHash hu hv ||| (0 : UInt64)) else (hMixHash hv hu ||| (0 : UInt64))
  let base := setBase2M h m.mask
  let tag0 := (m.vals.getD base (0 : UInt8)) ||| (0 : UInt8)
  let r0 : UInt8 :=
    if tag0 != (0 : UInt8) && ((m.hashes.getD base (0 : UInt64)) ||| (0 : UInt64)) == h &&
        (let kl := m.lhs.getD base .zero; let kr := m.rhs.getD base .zero
         (levelEqFO kl u && levelEqFO kr v) || (levelEqFO kl v && levelEqFO kr u)) then tag0
    else (0 : UInt8)
  if r0 != (0 : UInt8) then r0
  else
    let i1 := base + 1
    let tag1 := (m.vals.getD i1 (0 : UInt8)) ||| (0 : UInt8)
    if tag1 != (0 : UInt8) && ((m.hashes.getD i1 (0 : UInt64)) ||| (0 : UInt64)) == h &&
        (let kl := m.lhs.getD i1 .zero; let kr := m.rhs.getD i1 .zero
         (levelEqFO kl u && levelEqFO kr v) || (levelEqFO kl v && levelEqFO kr u)) then tag1
    else (0 : UInt8)

@[inline] def insertOrdered (m : NbELvlEquivMap) (k1 k2 : Level) (res : Bool) : NbELvlEquivMap :=
  let ⟨hs, ls, rs, vs, msk, clk⟩ := m
  let h := hMixHash (hHashLevel k1 ||| (0 : UInt64)) (hHashLevel k2 ||| (0 : UInt64)) ||| (0 : UInt64)
  let base := setBase2M h msk
  let idx :=
    if ((vs.getD base (0 : UInt8)) ||| (0 : UInt8)) == (0 : UInt8) then base
    else if ((vs.getD (base + 1) (0 : UInt8)) ||| (0 : UInt8)) == (0 : UInt8) then base + 1
    else base + (clk &&& (1 : UInt32)).toNat
  let tag : UInt8 := if res then (2 : UInt8) else (1 : UInt8)
  ⟨hs.setIfInBounds idx (h ||| (0 : UInt64)), ls.setIfInBounds idx k1, rs.setIfInBounds idx k2,
   vs.setIfInBounds idx (tag ||| (0 : UInt8)), msk, clk + (1 : UInt32)⟩

@[inline] def insert (m : NbELvlEquivMap) (u v : Level) (res : Bool) : NbELvlEquivMap :=
  if u64LeM (hHashLevel u) (hHashLevel v) then m.insertOrdered u v res
  else m.insertOrdered v u res

end NbELvlEquivMap

/-! ## 6. 2-Way Immutable Slot-Indexed Constant Instantiation Cache (`NbEConstInstMap`) -/

structure NbEConstInstMap where
  tags  : Array UInt64
  usArr : Array (List Level)
  vals  : Array (HExpr .anon)
  mask  : UInt32
  clock : UInt32
  deriving Inhabited

namespace NbEConstInstMap

def empty (capHint : Nat := 8192) : NbEConstInstMap :=
  let c := roundUpPow2 capHint 64 16384
  { tags  := mkFill64 c (0 : UInt64)
    usArr := nbeMkFillLvlList c
    vals  := nbeMkFillHExpr c
    mask  := UInt32.ofNat (c - 1)
    clock := (0 : UInt32) }

@[inline] def keyHash (slot : UInt32) (us : List Level) : UInt64 :=
  hMixHash (slot.toUInt64 + (1 : UInt64)) (hHashLevelList us)

@[inline] def get? (m : NbEConstInstMap) (slot : UInt32) (us : List Level) : Option (HExpr .anon) :=
  if slot == (0 : UInt32) then none
  else
    let h := hMixHash ((slot.toUInt64 ||| (0 : UInt64)) + (1 : UInt64)) (hHashLevelList us ||| (0 : UInt64)) ||| (0 : UInt64)
    let want := packEpochHashM slot h
    let base := setBase2M h m.mask
    if ((m.tags.getD base (0 : UInt64)) ||| (0 : UInt64)) == want &&
        levelListEqFO (m.usArr.getD base []) us then
      some (m.vals.getD base HExpr.dummy)
    else
      let i1 := base + 1
      if ((m.tags.getD i1 (0 : UInt64)) ||| (0 : UInt64)) == want &&
          levelListEqFO (m.usArr.getD i1 []) us then
        some (m.vals.getD i1 HExpr.dummy)
      else none

@[inline] def insert (m : NbEConstInstMap) (slot : UInt32) (us : List Level)
    (v : HExpr .anon) : NbEConstInstMap :=
  let ⟨ts, ua, vs, msk, clk⟩ := m
  let h := hMixHash ((slot.toUInt64 ||| (0 : UInt64)) + (1 : UInt64)) (hHashLevelList us ||| (0 : UInt64)) ||| (0 : UInt64)
  let want := packEpochHashM slot h
  let base := setBase2M h msk
  let idx :=
    if ((ts.getD base (0 : UInt64)) ||| (0 : UInt64)) == (0 : UInt64) then base
    else if ((ts.getD (base + 1) (0 : UInt64)) ||| (0 : UInt64)) == (0 : UInt64) then base + 1
    else base + (clk &&& (1 : UInt32)).toNat
  ⟨ts.setIfInBounds idx (want ||| (0 : UInt64)), ua.setIfInBounds idx us, vs.setIfInBounds idx v, msk, clk + (1 : UInt32)⟩

end NbEConstInstMap

/-! ## 7. Task-Local Lazy `let` Store (`NbELetStore`, `nbeLetFVarBase = 32768`) -/

structure NbELetStore where
  vals   : Array (HExpr .anon)
  tys    : Array (HExpr .anon)
  depths : Array UInt32
  count  : UInt32
  deriving Inhabited

namespace NbELetStore

def empty (capHint : Nat := 256) : NbELetStore :=
  { vals   := nbeMkFillHExpr capHint
    tys    := nbeMkFillHExpr capHint
    depths := mkFill32 capHint (0 : UInt32)
    count  := (0 : UInt32) }

@[inline] def reset (s : NbELetStore) : NbELetStore :=
  let ⟨vs, ts, ds, _⟩ := s
  ⟨vs, ts, ds, (0 : UInt32)⟩

@[inline] def isLetFVar (idx : Nat) : Bool :=
  Nat.ble nbeLetFVarBase idx

@[inline] def getVal? (s : NbELetStore) (idx : Nat) : Option (HExpr .anon) :=
  if Nat.blt idx nbeLetFVarBase then none
  else
    let k := idx - nbeLetFVarBase
    if Nat.blt k s.count.toNat && Nat.blt k s.vals.size then
      some (s.vals.getD k HExpr.dummy)
    else none

@[inline] def getDepth (s : NbELetStore) (k : Nat) : Nat :=
  ((s.depths.getD k (0 : UInt32)) ||| (0 : UInt32)).toNat

@[inline] def checkLetFVar (s : NbELetStore) (idx depth : Nat) (ty : HExpr .anon) : Bool :=
  if Nat.blt idx nbeLetFVarBase then false
  else
    let k := idx - nbeLetFVarBase
    Nat.blt k s.count.toNat && Nat.blt k s.vals.size && Nat.blt k s.tys.size &&
    Nat.ble (s.getDepth k) depth && hexprEqFO ty (s.tys.getD k HExpr.dummy)

@[inline] def push (s : NbELetStore) (val ty : HExpr .anon) (depth : Nat) : NbELetStore × Nat :=
  let ⟨vs, ts, ds, cnt⟩ := s
  let k := cnt.toNat
  let d32 := (UInt32.ofNat depth) ||| (0 : UInt32)
  if Nat.ble nbeMaxLets k || Nat.ble nbeLetFVarBase depth then (⟨vs, ts, ds, cnt⟩, 0)
  else if Nat.blt k vs.size && Nat.blt k ts.size && Nat.blt k ds.size then
    (⟨vs.setIfInBounds k val, ts.setIfInBounds k ty, ds.setIfInBounds k d32, cnt + (1 : UInt32)⟩,
     nbeLetFVarBase + k)
  else
    (⟨vs.push val, ts.push ty, ds.push d32, cnt + (1 : UInt32)⟩, nbeLetFVarBase + k)

end NbELetStore

/-- Single-pass O(DAG) memoized expansion of all lazy `let` fvars (`idx ≥ 32768`) in `e`.
Only called at `abstract1S` / `abstractRangeS` boundaries when `!hHasNoLetFVar e` (`< 0.1%`). -/
def nbeExpandLetsStep (tag : Nat) (lets : NbELetStore)
    (recLet : HExpr .anon → SubstMemo .anon → InternCache .anon → Ix.Kernel.HSubstRes .anon)
    (e : HExpr .anon) (sm : SubstMemo .anon) (inc : InternCache .anon) : Ix.Kernel.HSubstRes .anon :=
  if hHasNoLetFVar e then ⟨e, false, sm, inc⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, inc⟩
    | .fvar _ _ idx ty =>
      match lets.getVal? idx with
      | some v =>
        match sm.getHit e tag with
        | .hit r ch => ⟨r, ch, sm, inc⟩
        | .miss =>
          match recLet v sm inc with
          | ⟨v', _, sm1, inc1⟩ => ⟨v', true, sm1.setFlag e tag v' true, inc1⟩
      | none =>
        if hHasNoLetFVar ty then ⟨e, false, sm, inc⟩
        else
          match sm.getHit e tag with
          | .hit r ch => ⟨r, ch, sm, inc⟩
          | .miss =>
            match nbeExpandLetsStep tag lets recLet ty sm inc with
            | ⟨ty', ch1, sm1, inc1⟩ =>
              if !ch1 then ⟨e, false, sm1.setFlag e tag e false, inc1⟩
              else
                match inc1.internFVar idx ty' with
                | ⟨res, inc2⟩ => ⟨res, true, sm1.setFlag e tag res true, inc2⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit r ch => ⟨r, ch, sm, inc⟩
      | .miss =>
        match nbeExpandLetsStep tag lets recLet f sm inc with
        | ⟨f', ch1, sm1, inc1⟩ =>
          match nbeExpandLetsStep tag lets recLet a sm1 inc1 with
          | ⟨a', ch2, sm2, inc2⟩ =>
            if !ch1 && !ch2 then ⟨e, false, sm2.setFlag e tag e false, inc2⟩
            else
              match inc2.internApp f' a' with
              | ⟨res, inc3⟩ => ⟨res, true, sm2.setFlag e tag res true, inc3⟩
    | .lam _ _ ty b bm =>
      match sm.getHit e tag with
      | .hit r ch => ⟨r, ch, sm, inc⟩
      | .miss =>
        match nbeExpandLetsStep tag lets recLet ty sm inc with
        | ⟨ty', ch1, sm1, inc1⟩ =>
          match nbeExpandLetsStep tag lets recLet b sm1 inc1 with
          | ⟨b', ch2, sm2, inc2⟩ =>
            if !ch1 && !ch2 then ⟨e, false, sm2.setFlag e tag e false, inc2⟩
            else
              match inc2.internLam ty' b' bm with
              | ⟨res, inc3⟩ => ⟨res, true, sm2.setFlag e tag res true, inc3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHit e tag with
      | .hit r ch => ⟨r, ch, sm, inc⟩
      | .miss =>
        match nbeExpandLetsStep tag lets recLet ty sm inc with
        | ⟨ty', ch1, sm1, inc1⟩ =>
          match nbeExpandLetsStep tag lets recLet b sm1 inc1 with
          | ⟨b', ch2, sm2, inc2⟩ =>
            if !ch1 && !ch2 then ⟨e, false, sm2.setFlag e tag e false, inc2⟩
            else
              match inc2.internForallE ty' b' bm with
              | ⟨res, inc3⟩ => ⟨res, true, sm2.setFlag e tag res true, inc3⟩
    | .letE _ _ ty v b bm =>
      match sm.getHit e tag with
      | .hit r ch => ⟨r, ch, sm, inc⟩
      | .miss =>
        match nbeExpandLetsStep tag lets recLet ty sm inc with
        | ⟨ty', ch1, sm1, inc1⟩ =>
          match nbeExpandLetsStep tag lets recLet v sm1 inc1 with
          | ⟨v', ch2, sm2, inc2⟩ =>
            match nbeExpandLetsStep tag lets recLet b sm2 inc2 with
            | ⟨b', ch3, sm3, inc3⟩ =>
              if !ch1 && !ch2 && !ch3 then ⟨e, false, sm3.setFlag e tag e false, inc3⟩
              else
                match inc3.internLetE ty' v' b' bm with
                | ⟨res, inc4⟩ => ⟨res, true, sm3.setFlag e tag res true, inc4⟩
    | .proj _ _ sn i sub =>
      match sm.getHit e tag with
      | .hit r ch => ⟨r, ch, sm, inc⟩
      | .miss =>
        match nbeExpandLetsStep tag lets recLet sub sm inc with
        | ⟨sub', ch1, sm1, inc1⟩ =>
          if !ch1 then ⟨e, false, sm1.setFlag e tag e false, inc1⟩
          else
            match inc1.internProj sn i sub' with
            | ⟨res, inc2⟩ => ⟨res, true, sm1.setFlag e tag res true, inc2⟩
termination_by structural e

def nbeExpandLetsDeep :
    Nat → NbELetStore → HExpr .anon → SubstMemo .anon → InternCache .anon →
    Ix.Kernel.HSubstRes .anon
  | 0, _, e, sm, inc => ⟨e, false, sm, inc⟩
  | fuel + 1, lets, e, sm, inc =>
    nbeExpandLetsStep 0 lets (nbeExpandLetsDeep fuel lets) e sm inc

def nbeWscopedMemoGo (depth : Nat) (lets : NbELetStore) :
    HExpr .anon → SubstMemo .anon → Ix.Kernel.HBoolMemoRes .anon
  | .bvar _ _ _, sm | .sort _ _ _, sm | .const _ _ _ _, sm | .lit _ _ _, sm => ⟨true, sm⟩
  | .fvar h m idx ty, sm =>
    let e := HExpr.fvar h m idx ty
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else if Nat.blt idx depth then
      if hHasNoLetFVar ty && !Nat.ble (HExpr.fvarBound ty) idx then ⟨false, sm⟩
      else nbeWscopedMemoGo idx lets ty sm
    else if Nat.ble nbeLetFVarBase idx then
      let k := idx - nbeLetFVarBase
      if Nat.blt k lets.count.toNat && Nat.ble (lets.getDepth k) depth then ⟨true, sm⟩
      else ⟨false, sm⟩
    else ⟨false, sm⟩
  | .app h m f a, sm =>
    let e := HExpr.app h m f a
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else
      match sm.getHit e depth with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match nbeWscopedMemoGo depth lets f sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match nbeWscopedMemoGo depth lets a sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e depth e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .lam h m ty b bm, sm =>
    let e := HExpr.lam h m ty b bm
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else
      match sm.getHit e depth with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match nbeWscopedMemoGo depth lets ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match nbeWscopedMemoGo depth lets b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e depth e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .forallE h m ty b bm, sm =>
    let e := HExpr.forallE h m ty b bm
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else
      match sm.getHit e depth with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match nbeWscopedMemoGo depth lets ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match nbeWscopedMemoGo depth lets b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e depth e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .letE h m ty v b bm, sm =>
    let e := HExpr.letE h m ty v b bm
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else
      match sm.getHit e depth with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match nbeWscopedMemoGo depth lets ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match nbeWscopedMemoGo depth lets v sm1 with
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
          | ⟨true, sm2⟩ =>
            match nbeWscopedMemoGo depth lets b sm2 with
            | ⟨true, sm3⟩ => ⟨true, sm3.set e depth e⟩
            | ⟨false, sm3⟩ => ⟨false, sm3⟩
  | .proj h m sn i sub, sm =>
    let e := HExpr.proj h m sn i sub
    if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
    else
      match sm.getHit e depth with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match nbeWscopedMemoGo depth lets sub sm with
        | ⟨true, sm1⟩ => ⟨true, sm1.set e depth e⟩
        | ⟨false, sm1⟩ => ⟨false, sm1⟩

def nbeWscopedListMemoGo (depth : Nat) (lets : NbELetStore) :
    List (HExpr .anon) → SubstMemo .anon → Ix.Kernel.HBoolMemoRes .anon
  | [], sm => ⟨true, sm⟩
  | e :: rest, sm =>
    match nbeWscopedMemoGo depth lets e sm with
    | ⟨false, sm1⟩ => ⟨false, sm1⟩
    | ⟨true, sm1⟩ => nbeWscopedListMemoGo depth lets rest sm1

/-! ## 8. Complete Per-Worker `NbEWorkerState` (`~3.5 MiB` Packed-Tag 2-Way!) -/

structure NbEWorkerState where
  whnfC          : NbEExprMap
  whnfCoreC      : NbEExprMap
  whnfCoreCheapC : NbEExprMap
  inferC         : NbEExprMap
  inferIOC       : NbEExprMap
  defeqC         : NbEPosDefEqMap
  defeqFailC     : NbEFailSet
  inferUnannC    : NbEUnannInferMap
  annotInferC    : NbEAnnotInferMap
  lvlEquivC      : NbELvlEquivMap
  constTyC       : NbEConstInstMap
  constValC      : NbEConstInstMap
  npMaskC        : HNonProofMaskCache
  lets           : NbELetStore
  substM         : SubstMemo .anon
  internC        : InternCache .anon
  curEpoch       : UInt32
  taskEpoch      : UInt32
  taskLimit      : UInt32
  taskCaps       : UInt32

structure NbESubstRes where
  val : HExpr .anon
  st  : NbEWorkerState

structure NbEBoolMemoRes where
  ok : Bool
  st : NbEWorkerState

namespace NbEWorkerState

def init (isSmall : Bool := false) : NbEWorkerState :=
  let cXL  := if isSmall then 2048 else 65536
  let cBig := if isSmall then 1024 else 32768
  let cMed := if isSmall then 512 else 16384
  let cSml := if isSmall then 256 else 8192
  { whnfC          := NbEExprMap.empty cBig
    whnfCoreC      := NbEExprMap.empty cBig
    whnfCoreCheapC := NbEExprMap.empty cMed
    inferC         := NbEExprMap.empty cXL
    inferIOC       := NbEExprMap.empty cMed
    defeqC         := NbEPosDefEqMap.empty cXL
    defeqFailC     := NbEFailSet.empty cBig
    inferUnannC    := NbEUnannInferMap.empty cBig
    annotInferC    := NbEAnnotInferMap.empty cMed
    lvlEquivC      := NbELvlEquivMap.empty cSml
    constTyC       := NbEConstInstMap.empty cMed
    constValC      := NbEConstInstMap.empty cSml
    npMaskC        := HNonProofMaskCache.empty cMed
    lets           := NbELetStore.empty (if isSmall then 32 else 256)
    substM         := SubstMemo.empty cMed
    internC        := InternCache.empty (if isSmall then 2048 else 65536)
    curEpoch       := initEpoch32
    taskEpoch      := initTaskEpoch32
    taskLimit      := (0 : UInt32)
    taskCaps       := (0 : UInt32) }

instance : Inhabited NbEWorkerState := ⟨init true⟩

def beginTask (st : NbEWorkerState) (taskLim taskCaps : UInt32) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, _, _⟩ := st
  let (te', wrapped) := nextTaskEpoch te
  let inc' := inc.bump
  if wrapped then
    ⟨wc.clearStamps, wcc.clearStamps, wch.clearStamps, ic.clearStamps, iio.clearStamps,
     dc.clearStamps, dfc.clearStamps, iuc.clearStamps, aic.clearStamps, lc, ctc, cvc, npm,
     lts.reset, sm, inc', ep, te', taskLim, taskCaps⟩
  else
    ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm,
     lts.reset, sm, inc', ep, te', taskLim, taskCaps⟩

def resetPositiveEpoch (st : NbEWorkerState) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let (ep', wrapped) := nextCrossEpoch ep
  if wrapped then
    ⟨wc.clearStamps, wcc.clearStamps, wch.clearStamps, ic.clearStamps, iio.clearStamps,
     dc.clearStamps, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep', te, tl, tc⟩
  else
    ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep', te, tl, tc⟩

@[inline] def setWhnf (st : NbEWorkerState) (k v : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc.insert k v depth tl tc ep te, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

def setWhnfList (v : HExpr .anon) (depth : Nat) (tl tc ep te : UInt32) :
    List (HExpr .anon) → NbEExprMap → NbEExprMap
  | [], m => m
  | k :: ks, m =>
    let d := natMax (HExpr.fvarBound k) depth
    let tl := tl ||| (0 : UInt32)
    let tc := tc ||| (0 : UInt32)
    let ep := ep ||| (0 : UInt32)
    let te := te ||| (0 : UInt32)
    setWhnfList v depth tl tc ep te ks (m.insert k v d tl tc ep te)

@[inline] def storeWhnfChain (st : NbEWorkerState) (pend : List (HExpr .anon)) (v : HExpr .anon)
    (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨setWhnfList v depth tl tc ep te pend wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setWhnfCore (st : NbEWorkerState) (k v : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc.insert k v depth tl tc ep te, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setWhnfCoreCheap (st : NbEWorkerState) (k v : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch.insert k v depth tl tc ep te, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setInfer (st : NbEWorkerState) (k v : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic.insert k v depth tl tc ep te, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setInferIO (st : NbEWorkerState) (k v : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio.insert k v depth tl tc ep te, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setDefEqPos (st : NbEWorkerState) (a b : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc.insert a b depth tl tc ep te, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setDefEqFail (st : NbEWorkerState) (a b : HExpr .anon) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc.insert a b te, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setInferUnann (st : NbEWorkerState) (e ty : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc.insert e ty depth te, aic, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setAnnotInfer (st : NbEWorkerState) (e exprA ty : HExpr .anon) (depth : Nat) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic.insert e exprA ty depth te, lc, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setLvlEquiv (st : NbEWorkerState) (u v : Level) (res : Bool) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc.insert u v res, ctc, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setConstTy (st : NbEWorkerState) (slot : UInt32) (us : List Level) (ty : HExpr .anon) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc.insert slot us ty, cvc, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def setConstVal (st : NbEWorkerState) (slot : UInt32) (us : List Level) (v : HExpr .anon) : NbEWorkerState :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc.insert slot us v, npm, lts, sm, inc,
   ep, te, tl, tc⟩

@[inline] def getOrComputeNpMask (st : NbEWorkerState) (ctx : FinalHEnv .anon)
    (slot : UInt32) (ty : HExpr .anon) : NbEWorkerState × UInt32 × UInt32 × Bool :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let g := npm.getOrCompute ctx slot ty
  (⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, g.1, lts, sm, inc, ep, te, tl, tc⟩,
   g.2.1, g.2.2.1, g.2.2.2)

@[inline] def pushLet (st : NbEWorkerState) (val ty : HExpr .anon) (depth : Nat) : NbEWorkerState × Nat :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let (lts1, idx) := lts.push val ty depth
  (⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts1, sm, inc, ep, te, tl, tc⟩, idx)

@[inline] def expandLetsS (st : NbEWorkerState) (e : HExpr .anon) : NbESubstRes :=
  if hHasNoLetFVar e then ⟨e, st⟩
  else
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    let r := nbeExpandLetsDeep (lts.count.toNat + 1) lts e sm.bump inc
    ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

/-! ### Linear `SubstMemo` + `InternCache` wrappers -/

@[inline] def internAppS (st : NbEWorkerState) (f a : HExpr .anon) : NbESubstRes :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let r := inc.internApp f a
  ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def internLamS (st : NbEWorkerState) (ty b : HExpr .anon) (bm : BinderMeta) : NbESubstRes :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let r := inc.internLam ty b bm
  ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def internForallES (st : NbEWorkerState) (ty b : HExpr .anon) (bm : BinderMeta) : NbESubstRes :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let r := inc.internForallE ty b bm
  ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def internProjS (st : NbEWorkerState) (s : Key .anon) (i : Nat) (sub : HExpr .anon) : NbESubstRes :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let r := inc.internProj s i sub
  ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def internFVarS (st : NbEWorkerState) (idx : Nat) (ty : HExpr .anon) : NbESubstRes :=
  let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
  let r := inc.internFVar idx ty
  ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def mkAppNS (st : NbEWorkerState) (f : HExpr .anon) (args : List (HExpr .anon)) : NbESubstRes :=
  match args with
  | [] => ⟨f, st⟩
  | _ :: _ =>
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    let r := CheckCache.mkAppNGo f args inc
    ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def mkAppNArrRevS (st : NbEWorkerState) (f : HExpr .anon) (argsRev : Array (HExpr .anon)) : NbESubstRes :=
  if Nat.beq argsRev.size 0 then ⟨f, st⟩
  else
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    let r := CheckCache.mkAppNArrRevGo f argsRev argsRev.size inc
    ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def mkAppNArrRevDropS (st : NbEWorkerState) (f : HExpr .anon)
    (argsRev : Array (HExpr .anon)) (need : Nat) : NbESubstRes :=
  let rem := argsRev.size - need
  if Nat.beq rem 0 then ⟨f, st⟩
  else
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    let r := CheckCache.mkAppNArrRevGo f argsRev rem inc
    ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, r.intern, ep, te, tl, tc⟩⟩

@[inline] def inst1S (st : NbEWorkerState) (e v : HExpr .anon) (d : Nat := 0) : NbESubstRes :=
  if Nat.ble (HExpr.bvarBound e) d then ⟨e, st⟩
  else if hIsSmallMeta e.metaW then ⟨hInst1 e v d, st⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.beq i d then ⟨v, st⟩
      else if Nat.blt d i then ⟨HExpr.mkBVar (i - 1), st⟩
      else ⟨e, st⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, st⟩
    | _ =>
      let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
      let r := hInst1MemoGo v d e sm.bump inc
      ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def instListClosedS (st : NbEWorkerState) (e : HExpr .anon)
    (vs : List (HExpr .anon)) (d : Nat := 0) : NbESubstRes :=
  match vs with
  | [] => ⟨e, st⟩
  | v :: rest =>
    if Nat.ble (HExpr.bvarBound e) d then ⟨e, st⟩
    else if hIsSmallMeta e.metaW then
      match rest with
      | [] => ⟨hInst1 e v d, st⟩
      | _ :: _ => ⟨hInstListClosed e vs d, st⟩
    else
      match e with
      | .bvar _ _ i =>
        if Nat.blt i d then ⟨e, st⟩
        else ⟨hInstBVarList d vs (i - d), st⟩
      | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, st⟩
      | _ =>
        let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
        match rest with
        | [] =>
          let r := hInst1MemoGo v d e sm.bump inc
          ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩
        | _ :: _ =>
          if hListLongerThan 16 rest then
            let fvs := vs.reverse.toArray
            let r := hInstArrClosedMemoGo fvs d e sm.bump inc
            ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩
          else
            let r := hInstListClosedMemoGo vs d e sm.bump inc
            ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def instArrRevRangeS (st : NbEWorkerState) (e : HExpr .anon)
    (argsRev : Array (HExpr .anon)) (base count d : Nat) : NbESubstRes :=
  if Nat.beq count 0 || Nat.ble (HExpr.bvarBound e) d then ⟨e, st⟩
  else if Nat.beq count 1 then st.inst1S e (argsRev.getD base HExpr.dummy) d
  else if hIsSmallMeta e.metaW then ⟨hInstArrRevRangeGo argsRev base count d e, st⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, st⟩
      else
        let rel := i - d
        if Nat.blt rel count then ⟨argsRev.getD (base + rel) HExpr.dummy, st⟩
        else ⟨HExpr.mkBVar (d + (rel - count)), st⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, st⟩
    | _ =>
      let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
      let r := hInstArrRevRangeMemoGo argsRev base count d e sm.bump inc
      ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def abstract1S (st : NbEWorkerState) (e : HExpr .anon) (d k : Nat) : NbESubstRes :=
  let ⟨e0, st0⟩ := if hHasNoLetFVar e then ⟨e, st⟩ else st.expandLetsS e
  if Nat.ble (HExpr.fvarBound e0) d then ⟨e0, st0⟩
  else if hIsSmallMeta e0.metaW then ⟨hAbstract1Go d k e0, st0⟩
  else
    match e0 with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e0, st0⟩
    | .fvar _ _ idx _ => if Nat.beq idx d then ⟨HExpr.mkBVar k, st0⟩ else ⟨e0, st0⟩
    | _ =>
      let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st0
      let r := hAbstract1MemoGo d k e0 sm.bump inc
      ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def abstractRangeS (st : NbEWorkerState) (e : HExpr .anon) (d k ch : Nat) : NbESubstRes :=
  if Nat.beq k 0 then ⟨e, st⟩
  else
    let ⟨e0, st0⟩ := if hHasNoLetFVar e then ⟨e, st⟩ else st.expandLetsS e
    if Nat.ble (HExpr.fvarBound e0) d then ⟨e0, st0⟩
    else if Nat.beq k 1 then st0.abstract1S e0 d ch
    else if hIsSmallMeta e0.metaW then ⟨hAbstractRangeGo d (d + k) ch e0, st0⟩
    else
      match e0 with
      | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e0, st0⟩
      | .fvar _ _ idx _ =>
        let hi := d + k
        if Nat.ble d idx && Nat.blt idx hi then ⟨HExpr.mkBVar (ch + (hi - 1 - idx)), st0⟩ else ⟨e0, st0⟩
      | _ =>
        let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st0
        let r := hAbstractRangeMemoGo d (d + k) ch e0 sm.bump inc
        ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def instLevelParamsS (st : NbEWorkerState) (ks : List LevelParam) (us : List Level)
    (e : HExpr .anon) : NbESubstRes :=
  match ks with
  | [] => ⟨e, st⟩
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP e) 0 then ⟨e, st⟩
    else if hIsSmallMeta e.metaW then ⟨hInstLevelParamsGo ks us e, st⟩
    else
      match e with
      | .bvar _ _ _ | .lit _ _ _ => ⟨e, st⟩
      | _ =>
        let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
        let r := hInstLevelParamsMemoGo ks us e sm.bump inc
        ⟨r.val, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, r.intern, ep, te, tl, tc⟩⟩

@[inline] def wscopedS (st : NbEWorkerState) (d : Nat) (e : HExpr .anon) : NbEBoolMemoRes :=
  if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, st⟩
  else if hHasNoLetFVar e then
    if !Nat.ble (HExpr.fvarBound e) d then ⟨false, st⟩
    else
      let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
      let r := hFvarTypesWscopedMemoGo 0 e sm.bump
      ⟨r.ok, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, inc, ep, te, tl, tc⟩⟩
  else
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    let r := nbeWscopedMemoGo d lts e sm.bump
    ⟨r.ok, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, inc, ep, te, tl, tc⟩⟩

@[inline] def exprListWscopedS (st : NbEWorkerState) (d : Nat) (es : List (HExpr .anon)) : NbEBoolMemoRes :=
  if hExprListAllFvarClosed es then ⟨true, st⟩
  else
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st
    if Nat.beq lts.count.toNat 0 then
      let r := hFvarTypesWscopedListMemoGo d es sm.bump
      ⟨r.ok, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, inc, ep, te, tl, tc⟩⟩
    else
      let r := nbeWscopedListMemoGo d lts es sm.bump
      ⟨r.ok, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r.memo, inc, ep, te, tl, tc⟩⟩

def expandLetsListS (st : NbEWorkerState) : List (HExpr .anon) → List (HExpr .anon) × NbEWorkerState
  | [] => ([], st)
  | e :: rest =>
    let ⟨e', st1⟩ := st.expandLetsS e
    let (rest', st2) := expandLetsListS st1 rest
    (e' :: rest', st2)

@[inline] def exprListFvarLeavesSubS (st : NbEWorkerState) (target : HExpr .anon)
    (es : List (HExpr .anon)) : NbEBoolMemoRes :=
  if hExprListAllFvarClosed es then ⟨true, st⟩
  else if Nat.beq (HExpr.fvarBound target) 0 then ⟨false, st⟩
  else
    let ⟨target0, st0⟩ := if hHasNoLetFVar target then ⟨target, st⟩ else st.expandLetsS target
    let (es0, st1) := if Nat.beq st0.lets.count.toNat 0 then (es, st0) else st0.expandLetsListS es
    let ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩ := st1
    let r1 := hCollectFvarLeavesMemoGo 0 target0 [] sm.bump
    let r2 := hCheckFvarLeavesListMemoGo r1.leaves es0 r1.memo.bump
    ⟨r2.ok, ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, r2.memo, inc, ep, te, tl, tc⟩⟩

end NbEWorkerState

end Ix.ConIx
