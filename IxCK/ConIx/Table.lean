module

@[expose] public section

/-!
# Fixed-Capacity Epoch-Stamped Open-Addressed Tables (`IxCK.ConIx.Table`)

Track 1 foundation of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
* Fixed-capacity power-of-2 open-addressed `EpochMap32` (`UInt32 → UInt32`) and
  `EpochMap64` (`UInt64 → UInt32`) backed exclusively by `.packed .w32` /
  `.packed .w64` arrays.
* `O(1)` session reset via `UInt32` epoch tags (zero `free`, zero `memset`,
  with explicit wraparound stamp clearing at `0xFFFFFFFF`).
* Per-entry `reqLim` (`≤ task.limit`) and `caps` (`capsCompatible`) gating so
  positive cache hits remain sound across out-of-order namespace-scheduled tasks
  (refining `IxCK.Kernel.Rules.Transport.weaken`).
* Strictly `< 2^63` `UInt64` keys and constants so `IxCC --rc on --opt --nat-cells`
  never triggers `bigLitRefusal` or `rawResultRefusal`.
* Phase-A `EnvHashMap64` and `ShardedEnvMap64` isolated with distinct capacity
  offsets and `FieldTag` firewalls.
* Zero `Std.HashMap`, zero `USize`, zero `String`, zero `unsafe`, zero `partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

/-! ## `IxCC --nat-cells`-safe primitive comparisons (zero `BitVec` `Decidable` chains) -/

@[inline] def beqU8 (a b : UInt8) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqU32 (a b : UInt32) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqU64 (a b : UInt64) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqBool (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

@[inline] def u32Lt (a b : UInt32) : Bool := Nat.blt a.toNat b.toNat
@[inline] def u32Le (a b : UInt32) : Bool := Nat.ble a.toNat b.toNat
@[inline] def u64Lt (a b : UInt64) : Bool := Nat.blt a.toNat b.toNat
@[inline] def u64Le (a b : UInt64) : Bool := Nat.ble a.toNat b.toNat
@[inline] def u32Max (a b : UInt32) : UInt32 := if u32Le a b then b else a
@[inline] def u32Min (a b : UInt32) : UInt32 := if u32Le a b then a else b
@[inline] def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a
@[inline] def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

/-! ## Unified 32-bit handle space & unboxed sentinel return codes -/

/-- Empty / uninitialized handle sentinel (`0x0000_0000`). -/
def nullHandle : UInt32 := 0x00000000

/-- Canonical proof-blank handle (`0x0000_0001`, closed `isProofFast` witness). -/
def blankHandle : UInt32 := 0x00000001

/-- First persistent `PhaseA` expression node handle (`0x0000_0002`). -/
def firstNodeHandle : UInt32 := 0x00000002

/-- Bit 29 marks worker-local `PhaseB` `ScratchExprSoA` / `ScratchLevelSoA` handles. -/
def scratchFlag32 : UInt32 := 0x20000000

/-- Low 29 bits extract the local scratch index from a `PhaseB` handle. -/
def scratchIdxMask32 : UInt32 := 0x1FFFFFFF

/-- Low 30 bits cover the unified `PhaseA` + `PhaseB` handle space (`< 2^30`). -/
def handleMagMask32 : UInt32 := 0x3FFFFFFF

/-- Maximum persistent `PhaseA` handle count (`2^29`). -/
def maxPhaseAHandles : Nat := 0x20000000

/-- Unboxed register return: definite `false` (`isDefEq` / guard). -/
def falseSentinel32 : UInt32 := 0xFFFFFFFC

/-- Unboxed register return: format / resource decline (Arena exit code 2). -/
def declineSentinel32 : UInt32 := 0xFFFFFFFD

/-- Unboxed register return: fast-path bailout → delegate to verified `IxCK.Native`. -/
def fallbackSentinel32 : UInt32 := 0xFFFFFFFE

/-- Unboxed register return: table probe miss / hard error (`2^32 - 1`). -/
def notFound32 : UInt32 := 0xFFFFFFFF

/-- Accept-only top-level verdict (`1` = `ACCEPT`, `0` = `FALLBACK`). -/
def acceptVerdict32 : UInt32 := 1
def fallbackVerdict32 : UInt32 := 0

/-- Sentinel key marking an empty `UInt64` slot in Phase-A maps (`2^63 - 1`, `< 2^63`). -/
def emptyKey64 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- Mask restricting `UInt64` keys strictly below `2^63` (`--nat-cells` safe). -/
def keyMask63 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- Initial epoch tag (epoch `0` is reserved for freshly cleared stamps). -/
def initEpoch32 : UInt32 := 1

/-- Maximum `UInt32` epoch before single linear stamp-clear wraparound. -/
def maxEpoch32 : UInt32 := 0xFFFFFFFF

@[inline] def isSentinel32 (x : UInt32) : Bool :=
  u32Le falseSentinel32 x

@[inline] def isValidHandle32 (x : UInt32) : Bool :=
  x != nullHandle && u32Lt x falseSentinel32

@[inline] def isScratchHandle (x : UInt32) : Bool :=
  (x &&& scratchFlag32) != (0 : UInt32)

@[inline] def scratchIndex (x : UInt32) : Nat :=
  (x &&& scratchIdxMask32).toNat

@[inline] def mkScratchHandle (locIdx : Nat) : UInt32 :=
  scratchFlag32 ||| (UInt32.ofNat locIdx &&& scratchIdxMask32)

/-! ## Packed declaration capability snapshots (`capsSnap : UInt32`)

Layout:
* `bit 0`: `hasNat` (`Nat`, `Nat.zero`, `Nat.succ` certified)
* `bit 1`: `hasStr` (`String` literal support certified)
* `bit 2`: `hasPUnit` (`PUnit` basis certified)
* `bit 3`: `hasEq` (`Eq` basis certified)
* `bit 4`: `hasQuot` (`Quot` basis certified)
* `bit 5`: `hasAnd` (`And` projection table certified)
* `bit 6`: `hasNatOps` (at least one accelerated `Nat` op certified)
* `bits 8..15`: `natOpCount` (monotone `0..15` count matching `NativeABI`)
* `bits 16..30`: per-op bitmask for the 15 `Nat` ops (`pred..shiftRight`)
-/

def capBitNat       : UInt32 := 0x00000001
def capBitStr       : UInt32 := 0x00000002
def capBitPUnit     : UInt32 := 0x00000004
def capBitEq        : UInt32 := 0x00000008
def capBitQuot      : UInt32 := 0x00000010
def capBitAnd       : UInt32 := 0x00000020
def capBitNatOps    : UInt32 := 0x00000040
def capFlagsMask    : UInt32 := 0xFFFF007F

@[inline] def capBitNatOp (opIdx : UInt32) : UInt32 :=
  if u32Lt opIdx (15 : UInt32) then (1 : UInt32) <<< ((16 : UInt32) + opIdx)
  else (0 : UInt32)

@[inline] def capsHasNat (c : UInt32) : Bool := (c &&& capBitNat) != (0 : UInt32)
@[inline] def capsHasStr (c : UInt32) : Bool := (c &&& capBitStr) != (0 : UInt32)
@[inline] def capsHasPUnit (c : UInt32) : Bool := (c &&& capBitPUnit) != (0 : UInt32)
@[inline] def capsHasEq (c : UInt32) : Bool := (c &&& capBitEq) != (0 : UInt32)
@[inline] def capsHasQuot (c : UInt32) : Bool := (c &&& capBitQuot) != (0 : UInt32)
@[inline] def capsHasAnd (c : UInt32) : Bool := (c &&& capBitAnd) != (0 : UInt32)
@[inline] def capsHasNatOp (c : UInt32) (opIdx : UInt32) : Bool :=
  (c &&& capBitNatOp opIdx) != (0 : UInt32)
@[inline] def capsNatOpCount (c : UInt32) : UInt32 :=
  (c >>> (8 : UInt32)) &&& (0xFF : UInt32)

@[inline] def packCapsSnap (hasNat hasStr hasPUnit hasEq hasQuot hasAnd : Bool)
    (natOpCount : UInt32) (natOpBits : UInt32) : UInt32 :=
  let b0 := if hasNat then capBitNat else (0 : UInt32)
  let b1 := if hasStr then capBitStr else (0 : UInt32)
  let b2 := if hasPUnit then capBitPUnit else (0 : UInt32)
  let b3 := if hasEq then capBitEq else (0 : UInt32)
  let b4 := if hasQuot then capBitQuot else (0 : UInt32)
  let b5 := if hasAnd then capBitAnd else (0 : UInt32)
  let ops := natOpBits &&& (0x7FFF0000 : UInt32)
  let b6 := if natOpCount != (0 : UInt32) || ops != (0 : UInt32) then capBitNatOps else (0 : UInt32)
  let cnt := (natOpCount &&& (0xFF : UInt32)) <<< (8 : UInt32)
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| cnt ||| ops

/-- Reflexive, transitive monotonicity test: every capability bit enabled in `entryCaps`
must also be enabled in `taskCaps`, and `entryCaps`'s `natOpCount ≤ taskCaps`'s `natOpCount`. -/
@[inline] def capsCompatible (entryCaps taskCaps : UInt32) : Bool :=
  if entryCaps == taskCaps then true
  else
    let eFlags := entryCaps &&& capFlagsMask
    ((eFlags &&& taskCaps) == eFlags) &&
      u32Le (capsNatOpCount entryCaps) (capsNatOpCount taskCaps)

/-! ## Hashing & `< 2^63` Key Packing (`--nat-cells` safe) -/

/-- Murmur3 / splitmix32 finalizer for 32-bit keys. -/
@[inline] def hash32 (k : UInt32) : UInt32 :=
  let x := k ^^^ (k >>> (16 : UInt32))
  let x := x * (0x85ebca6b : UInt32)
  let x := x ^^^ (x >>> (13 : UInt32))
  let x := x * (0xc2b2ae35 : UInt32)
  x ^^^ (x >>> (16 : UInt32))

/-- High-avalanche 64→32 bit mixer using `< 2^63` odd multipliers (`--nat-cells` safe). -/
@[inline] def hash64 (k : UInt64) : UInt32 :=
  let x := k ^^^ (k >>> (30 : UInt64))
  let x := x * (0x2545f4914f6cdd1d : UInt64)
  let x := x ^^^ (x >>> (27 : UInt64))
  let x := x * (0x5851f42d4c957f2d : UInt64)
  let x := x ^^^ (x >>> (31 : UInt64))
  x.toUInt32

/-- Strictly non-zero 32-bit structural hash (`0` reserved). -/
@[inline] def nonZeroHash32 (h : UInt32) : UInt32 :=
  if h == (0 : UInt32) then (1 : UInt32) else h

/-- Fast non-zero 32-bit structural hash combiner. -/
@[inline] def mixHash32 (a b : UInt32) : UInt32 :=
  nonZeroHash32 (hash32 (a ^^^ (b * (0x9e3779b9 : UInt32))))

/-- Pack two 30-bit unified handles (`< 2^30`) collision-free into a `< 2^60 < 2^63` key. -/
@[inline] def packPair30 (a b : UInt32) : UInt64 :=
  ((a &&& handleMagMask32).toUInt64 <<< (30 : UInt64)) |||
    (b &&& handleMagMask32).toUInt64

/-- Pack a 3-bit tag (`0..6`, disjoint from `emptyKey64`) and two 30-bit handles into `< 2^63`. -/
@[inline] def packTagPair30 (tag : UInt8) (a b : UInt32) : UInt64 :=
  let t := (tag.toUInt64 &&& (0x07 : UInt64)) <<< (60 : UInt64)
  t ||| packPair30 a b

/-- Pack a 4-bit tag (`0..14`) and two 29-bit indices into `< 2^62 < 2^63`. -/
@[inline] def packTagPair29 (tag : UInt8) (a b : UInt32) : UInt64 :=
  let hi := ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) |||
            ((a &&& scratchIdxMask32).toUInt64 <<< (29 : UInt64))
  hi ||| (b &&& scratchIdxMask32).toUInt64

/-- Pack a 31-bit value `a` and a 32-bit value `b` into `< 2^63`. -/
@[inline] def packPair31 (a b : UInt32) : UInt64 :=
  ((a &&& (0x7FFFFFFF : UInt32)).toUInt64 <<< (32 : UInt64)) ||| b.toUInt64

/-- 58-bit mixer using `< 2^63` multipliers (`--nat-cells` safe). -/
@[inline] def mix58 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ b) * (0x2545f4914f6cdd1d : UInt64)
  let x := x ^^^ (x >>> (29 : UInt64))
  (x * (0x5851f42d4c957f2d : UInt64)) &&& (0x03FFFFFFFFFFFFFF : UInt64)

/-- Pack a 4-bit tag (`0..14`) and a 58-bit hash into `< 2^62 < 2^63`. -/
@[inline] def packTagHash58 (tag : UInt8) (h : UInt64) : UInt64 :=
  ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) |||
    (h &&& (0x03FFFFFFFFFFFFFF : UInt64))

/-! ## Power-of-two capacity helpers -/

def roundUpPow2Loop : Nat → Nat → Nat → Nat
  | 0, cur, _ => cur
  | fuel + 1, cur, target =>
    if Nat.ble target cur then cur
    else roundUpPow2Loop fuel (cur * 2) target

/-- Round `n` up to a power of two in `[minCap, maxCap]` (where `minCap` is a power of two ≥ 8). -/
def roundUpPow2 (n : Nat) (minCap : Nat := 16) (maxCap : Nat := 1048576) : Nat :=
  let lo := if Nat.blt minCap 8 then 8 else minCap
  let target := if Nat.blt maxCap n then maxCap else n
  roundUpPow2Loop 32 lo target

/-! ## CSE- & `FieldTag`-isolated empty array & fill helpers -/

@[inline] def emptyU8 (cap : Nat) : Array UInt8 :=
  ((Array.emptyWithCapacity (cap + 1)).push (0xFF : UInt8)).pop

@[inline] def emptyU32 (cap : Nat) : Array UInt32 :=
  ((Array.emptyWithCapacity cap).push notFound32).pop

@[inline] def emptyU64 (cap : Nat) : Array UInt64 :=
  ((Array.emptyWithCapacity (cap + 2)).push emptyKey64).pop

/-- Non-inlined recursive zero whose static shape is always unbounded `.nat`,
guaranteeing `Array Nat` starts boxed under `--nat-cells`. -/
def mkBoxedNatZeroLoop : Nat → Nat → Nat
  | 0, x => Nat.shiftLeft (x - x) 65
  | k + 1, x => mkBoxedNatZeroLoop k (x + 1)

@[inline] def emptyNat (cap _seed : Nat) : Array Nat :=
  ((Array.emptyWithCapacity (cap + 3)).push (mkBoxedNatZeroLoop 0 cap)).pop

/-- Phase-A `EnvX`-isolated typed empty arrays (distinct capacity offsets `+21..+24`). -/
@[inline] def envEmptyU8 (cap : Nat) : Array UInt8 :=
  ((Array.emptyWithCapacity (cap + 21)).push (0xFF : UInt8)).pop

@[inline] def envEmptyU32 (cap : Nat) : Array UInt32 :=
  ((Array.emptyWithCapacity (cap + 22)).push notFound32).pop

@[inline] def envEmptyU64 (cap : Nat) : Array UInt64 :=
  ((Array.emptyWithCapacity (cap + 23)).push emptyKey64).pop

@[inline] def envEmptyNat (cap _seed : Nat) : Array Nat :=
  ((Array.emptyWithCapacity (cap + 24)).push (mkBoxedNatZeroLoop 0 (cap + 1))).pop

def mkFillU8Loop (v : UInt8) : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | 1, acc => acc.push (v ||| (0 : UInt8))
  | n + 2, acc =>
    let w := v ||| (0 : UInt8)
    mkFillU8Loop w n ((acc.push w).push w)

def mkFillU8 (n : Nat) (v : UInt8) : Array UInt8 :=
  mkFillU8Loop (v ||| (0 : UInt8)) n (emptyU8 n)

def mkFill32Loop (v : UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | 1, acc => acc.push (v ||| (0 : UInt32))
  | n + 2, acc =>
    let w := v ||| (0 : UInt32)
    mkFill32Loop w n ((acc.push w).push w)

def mkFill32 (n : Nat) (v : UInt32) : Array UInt32 :=
  mkFill32Loop (v ||| (0 : UInt32)) n (emptyU32 n)

def mkFill64Loop : Nat → Array UInt64 → UInt64 → Array UInt64
  | 0, acc, _ => acc
  | 1, acc, v => acc.push (v ||| (0 : UInt64))
  | n + 2, acc, v =>
    let w := v ||| (0 : UInt64)
    mkFill64Loop n ((acc.push w).push w) w

def mkFill64 (n : Nat) (v : UInt64) : Array UInt64 :=
  mkFill64Loop n (emptyU64 n) (v ||| (0 : UInt64))

def mkFillNatLoop : Nat → Array Nat → Nat → Array Nat
  | 0, acc, _ => acc
  | 1, acc, v => acc.push v
  | n + 2, acc, v => mkFillNatLoop n ((acc.push v).push v) v

def mkFillNat (n : Nat) (v : Nat) : Array Nat :=
  mkFillNatLoop n (emptyNat n n) v

def mkEnvFill32Loop : Array UInt32 → Nat → UInt32 → Array UInt32
  | acc, 0, _ => acc
  | acc, 1, v => acc.push (v ||| (0 : UInt32))
  | acc, n + 2, v =>
    let w := v ||| (0 : UInt32)
    mkEnvFill32Loop ((acc.push w).push w) n w

def mkEnvFill32 (n : Nat) (v : UInt32) : Array UInt32 :=
  mkEnvFill32Loop (envEmptyU32 n) n (v ||| (0 : UInt32))

def mkEnvFillNatLoop : Array Nat → Nat → Nat → Array Nat
  | acc, 0, _ => acc
  | acc, 1, v => acc.push v
  | acc, n + 2, v => mkEnvFillNatLoop ((acc.push v).push v) n v

def mkEnvFillNat (n : Nat) (v : Nat) : Array Nat :=
  mkEnvFillNatLoop (envEmptyNat n n) n v

/-- In-place linear zeroing of a `UInt32` stamp array (executed ONLY on `0xFFFFFFFF`
epoch wraparound — once every 4,294,967,295 sessions!). -/
def clearArray32Loop : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    clearArray32Loop rem (i + 1) (arr.setIfInBounds i (0 : UInt32))

def clearArray32 (arr : Array UInt32) : Array UInt32 :=
  clearArray32Loop arr.size 0 arr

/-! ## Unboxed hit result carrying `(val, reqLim)` -/

/-- Dedicated 2-word monomorphic probe hit carrying the cached value and its
`reqLim` (`val == notFound32` signals a miss). -/
structure EpochHit32 where
  val    : UInt32
  reqLim : UInt32
  deriving Inhabited

@[inline] def EpochHit32.miss : EpochHit32 := ⟨notFound32, 0⟩
@[inline] def EpochHit32.isHit (h : EpochHit32) : Bool := h.val != notFound32

/-! ## `EpochMap32`: fixed-capacity power-of-2 epoch-stamped `UInt32 → UInt32` table -/

/-- Fixed-capacity power-of-2 open-addressed `UInt32 → UInt32` table with `UInt32`
epoch stamps, per-entry `reqLim`, and capability snapshot `caps`.

Every slot `s` is live in session `curEpoch` iff `stamps[s] == curEpoch`.
Advancing `curEpoch → curEpoch + 1` invalidates all entries in `O(1)` time with
zero array writes; on wraparound at `maxEpoch32`, `clearStamps` zeroes `stamps`
in place and restarts at `initEpoch32 = 1`. -/
structure EpochMap32 where
  keys     : Array UInt32
  vals     : Array UInt32
  reqLim   : Array UInt32
  caps     : Array UInt32
  stamps   : Array UInt32
  mask     : UInt32
  maxProbe : UInt32
  deriving Inhabited

namespace EpochMap32

/-- Allocate a fixed-capacity power-of-2 `EpochMap32` (zeroed stamps, `maxProbe` clamped to `1..cap`). -/
def empty (cap : Nat := 1024) (maxProbe : Nat := 8) : EpochMap32 :=
  let c := roundUpPow2 cap 8 4194304
  let mp := natMin c (if Nat.blt maxProbe 1 then 1 else maxProbe)
  let c32 := UInt32.ofNat c
  { keys     := mkFill32 c (0 : UInt32)
    vals     := mkFill32 c notFound32
    reqLim   := mkFill32 c (0 : UInt32)
    caps     := mkFill32 c (0 : UInt32)
    stamps   := mkFill32 c (0 : UInt32)
    mask     := c32 - (1 : UInt32)
    maxProbe := UInt32.ofNat mp }

/-- Capacity (`keys.size`). -/
@[inline] def capacity (m : EpochMap32) : Nat := m.keys.size

def probeGetLoop (keys vals reqLim caps stamps : Array UInt32)
    (mask epoch taskLimit taskCaps k : UInt32) :
    Nat → UInt32 → EpochHit32
  | 0, _ => EpochHit32.miss
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then EpochHit32.miss
    else
      let cur := (keys.getD i (0 : UInt32)) ||| (0 : UInt32)
      if cur == k then
        let rl := (reqLim.getD i (0 : UInt32)) ||| (0 : UInt32)
        let cp := (caps.getD i (0 : UInt32)) ||| (0 : UInt32)
        if u32Le rl taskLimit && capsCompatible cp taskCaps then
          ⟨(vals.getD i notFound32) ||| (0 : UInt32), rl⟩
        else
          EpochHit32.miss
      else
        probeGetLoop keys vals reqLim caps stamps mask epoch taskLimit taskCaps k
          fuel ((idx + (1 : UInt32)) &&& mask)

/-- Lookup `k` at `(epoch, taskLimit, taskCaps)`, returning `(val, entryReqLim)` or `miss`. -/
@[inline] def getHit (m : EpochMap32) (k epoch taskLimit taskCaps : UInt32) : EpochHit32 :=
  if epoch == (0 : UInt32) || Nat.beq m.keys.size 0 then EpochHit32.miss
  else
    let idx := hash32 k &&& m.mask
    probeGetLoop m.keys m.vals m.reqLim m.caps m.stamps m.mask epoch taskLimit taskCaps k
      m.maxProbe.toNat idx

/-- Lookup `k` returning raw `UInt32` (`notFound32` on miss). -/
@[inline] def getRaw (m : EpochMap32) (k epoch taskLimit taskCaps : UInt32) : UInt32 :=
  (m.getHit k epoch taskLimit taskCaps).val

def probeSessionGetLoop (keys vals stamps : Array UInt32)
    (mask epoch k : UInt32) : Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then notFound32
    else if ((keys.getD i (0 : UInt32)) ||| (0 : UInt32)) == k then
      (vals.getD i notFound32) ||| (0 : UInt32)
    else
      probeSessionGetLoop keys vals stamps mask epoch k fuel ((idx + (1 : UInt32)) &&& mask)

/-- Simple zero-allocation epoch-only lookup (ignores `reqLim`/`caps`, for intra-session maps). -/
@[inline] def getSessionRaw (m : EpochMap32) (k epoch : UInt32) : UInt32 :=
  if epoch == (0 : UInt32) || Nat.beq m.keys.size 0 then notFound32
  else
    let idx := hash32 k &&& m.mask
    probeSessionGetLoop m.keys m.vals m.stamps m.mask epoch k m.maxProbe.toNat idx

def probeFindSlotLoop (keys stamps : Array UInt32) (mask epoch k homeIdx : UInt32) :
    Nat → UInt32 → UInt32
  | 0, _ => homeIdx
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then idx
    else if ((keys.getD i (0 : UInt32)) ||| (0 : UInt32)) == k then idx
    else probeFindSlotLoop keys stamps mask epoch k homeIdx fuel ((idx + (1 : UInt32)) &&& mask)

/-- Insert or overwrite `(k ↦ (v, rLim, cSnap))` in-place for `epoch`.
Bounded probe window evicts `homeIdx` if all `maxProbe` slots are occupied,
guaranteeing strictly `O(1)` worst-case insert with zero reallocation. -/
def insert (m : EpochMap32) (k v rLim cSnap epoch : UInt32) : EpochMap32 :=
  if epoch == (0 : UInt32) || Nat.beq m.keys.size 0 then m
  else
    let k := k ||| (0 : UInt32)
    let v := v ||| (0 : UInt32)
    let rLim := rLim ||| (0 : UInt32)
    let cSnap := cSnap ||| (0 : UInt32)
    let epoch := epoch ||| (0 : UInt32)
    let ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩ := m
    let homeIdx := hash32 k &&& mask
    let slotIdx := probeFindSlotLoop keys stamps mask epoch k homeIdx maxProbe.toNat homeIdx
    let s := slotIdx.toNat
    { keys     := keys.setIfInBounds s k
      vals     := vals.setIfInBounds s v
      reqLim   := reqLim.setIfInBounds s rLim
      caps     := caps.setIfInBounds s cSnap
      stamps   := stamps.setIfInBounds s epoch
      mask
      maxProbe }

/-- Linearly zero `stamps` in-place (called ONLY on `maxEpoch32` wraparound). -/
def clearStamps (m : EpochMap32) : EpochMap32 :=
  let ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩ := m
  { keys, vals, reqLim, caps, stamps := clearArray32 stamps, mask, maxProbe }

/-! ### Specification invariants for Track 3 (`IxCK.ConIx.Verify.EpochTable`) -/

/-- Structural well-formedness: all 5 parallel arrays share the same positive size
and `(idx &&& mask) < size` for every `idx`. -/
def WellFormed (m : EpochMap32) : Prop :=
  0 < m.keys.size ∧
  m.vals.size = m.keys.size ∧
  m.reqLim.size = m.keys.size ∧
  m.caps.size = m.keys.size ∧
  m.stamps.size = m.keys.size ∧
  m.mask.toNat + 1 = m.keys.size

/-- Every stamp is bounded by the current epoch (`≤ epoch`), so bumping
`epoch → epoch + 1` (without overflow) vacuously clears every slot in `O(1)`. -/
def StampsBounded (m : EpochMap32) (epoch : UInt32) : Prop :=
  ∀ i : Nat, i < m.stamps.size → (m.stamps[i]!).toNat ≤ epoch.toNat

/-- Semantic soundness invariant: every slot stamped with `epoch` satisfies `P`. -/
def Inv (P : UInt32 → UInt32 → UInt32 → UInt32 → Prop)
    (m : EpochMap32) (epoch : UInt32) : Prop :=
  WellFormed m ∧
  StampsBounded m epoch ∧
  ∀ i : Nat, i < m.keys.size →
    m.stamps[i]! = epoch →
    P m.keys[i]! m.vals[i]! m.reqLim[i]! m.caps[i]!

end EpochMap32

/-! ## `EpochMap64`: fixed-capacity power-of-2 epoch-stamped `UInt64 → UInt32` table -/

@[inline] def key64Lo (k : UInt64) : UInt32 := k.toUInt32
@[inline] def key64Hi (k : UInt64) : UInt32 := (k >>> (32 : UInt64)).toUInt32
@[inline] def key64Join (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< (32 : UInt64))

/-- Fixed-capacity power-of-2 open-addressed `UInt64 → UInt32` table backed by unboxed
`(keysLo, keysHi : Array UInt32)` (`.packed .w32` in `IxCC`, zero `UInt64` heap-boxing
in Lean 4 C!) with `UInt32` epoch stamps, `reqLim`, and `caps` (keys `< 2^63`). -/
structure EpochMap64 where
  keysLo   : Array UInt32
  keysHi   : Array UInt32
  vals     : Array UInt32
  reqLim   : Array UInt32
  caps     : Array UInt32
  stamps   : Array UInt32
  mask     : UInt32
  maxProbe : UInt32
  deriving Inhabited

namespace EpochMap64

/-- Allocate a fixed-capacity power-of-2 `EpochMap64` (zeroed stamps). -/
def empty (cap : Nat := 1024) (maxProbe : Nat := 8) : EpochMap64 :=
  let c := roundUpPow2 cap 8 4194304
  let mp := natMin c (if Nat.blt maxProbe 1 then 1 else maxProbe)
  let c32 := UInt32.ofNat c
  { keysLo   := mkFill32 c (0 : UInt32)
    keysHi   := mkFill32 c (0 : UInt32)
    vals     := mkFill32 c notFound32
    reqLim   := mkFill32 c (0 : UInt32)
    caps     := mkFill32 c (0 : UInt32)
    stamps   := mkFill32 c (0 : UInt32)
    mask     := c32 - (1 : UInt32)
    maxProbe := UInt32.ofNat mp }

@[inline] def capacity (m : EpochMap64) : Nat := m.keysLo.size

def probeGetLoop (keysLo keysHi vals reqLim caps stamps : Array UInt32)
    (mask epoch taskLimit taskCaps kLo kHi : UInt32) :
    Nat → UInt32 → EpochHit32
  | 0, _ => EpochHit32.miss
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then EpochHit32.miss
    else if ((keysLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == kLo &&
            ((keysHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == kHi then
      let rl := (reqLim.getD i (0 : UInt32)) ||| (0 : UInt32)
      let cp := (caps.getD i (0 : UInt32)) ||| (0 : UInt32)
      if u32Le rl taskLimit && capsCompatible cp taskCaps then
        ⟨(vals.getD i notFound32) ||| (0 : UInt32), rl⟩
      else
        EpochHit32.miss
    else
      probeGetLoop keysLo keysHi vals reqLim caps stamps mask epoch taskLimit taskCaps kLo kHi
        fuel ((idx + (1 : UInt32)) &&& mask)

/-- Lookup `k` at `(epoch, taskLimit, taskCaps)`, returning `(val, entryReqLim)` or `miss`. -/
@[inline] def getHit (m : EpochMap64) (k : UInt64) (epoch taskLimit taskCaps : UInt32) : EpochHit32 :=
  if epoch == (0 : UInt32) || Nat.beq m.keysLo.size 0 then EpochHit32.miss
  else
    let k := k &&& keyMask63
    let idx := hash64 k &&& m.mask
    probeGetLoop m.keysLo m.keysHi m.vals m.reqLim m.caps m.stamps m.mask epoch taskLimit taskCaps
      (key64Lo k) (key64Hi k) m.maxProbe.toNat idx

/-- Lookup `k` returning raw `UInt32` (`notFound32` on miss). -/
@[inline] def getRaw (m : EpochMap64) (k : UInt64) (epoch taskLimit taskCaps : UInt32) : UInt32 :=
  (m.getHit k epoch taskLimit taskCaps).val

def probeSessionGetLoop (keysLo keysHi vals stamps : Array UInt32)
    (mask epoch kLo kHi : UInt32) : Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then notFound32
    else if ((keysLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == kLo &&
            ((keysHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == kHi then
      (vals.getD i notFound32) ||| (0 : UInt32)
    else
      probeSessionGetLoop keysLo keysHi vals stamps mask epoch kLo kHi fuel ((idx + (1 : UInt32)) &&& mask)

/-- Zero-allocation intra-session epoch-only lookup (touches ONLY `stamps`/`keysLo`/`keysHi`/`vals`,
zero `EpochHit32` boxing, zero `reqLim`/`caps` reads — used by `hc`, `substMemo`, `instC`, `defeqFailC`). -/
@[inline] def getSessionRaw (m : EpochMap64) (k : UInt64) (epoch : UInt32) : UInt32 :=
  if epoch == (0 : UInt32) || Nat.beq m.keysLo.size 0 then notFound32
  else
    let k := k &&& keyMask63
    let idx := hash64 k &&& m.mask
    probeSessionGetLoop m.keysLo m.keysHi m.vals m.stamps m.mask epoch
      (key64Lo k) (key64Hi k) m.maxProbe.toNat idx

def probeFindSlotLoop (keysLo keysHi stamps : Array UInt32)
    (mask epoch kLo kHi homeIdx : UInt32) :
    Nat → UInt32 → UInt32
  | 0, _ => homeIdx
  | fuel + 1, idx =>
    let i := idx.toNat
    let st := (stamps.getD i (0 : UInt32)) ||| (0 : UInt32)
    if st != epoch then idx
    else if ((keysLo.getD i (0 : UInt32)) ||| (0 : UInt32)) == kLo &&
            ((keysHi.getD i (0 : UInt32)) ||| (0 : UInt32)) == kHi then idx
    else probeFindSlotLoop keysLo keysHi stamps mask epoch kLo kHi homeIdx fuel ((idx + (1 : UInt32)) &&& mask)

/-- Insert or overwrite `(k ↦ (v, rLim, cSnap))` in-place for `epoch` (`k` masked `< 2^63`). -/
def insert (m : EpochMap64) (k : UInt64) (v rLim cSnap epoch : UInt32) : EpochMap64 :=
  if epoch == (0 : UInt32) || Nat.beq m.keysLo.size 0 then m
  else
    let k := k &&& keyMask63
    let kLo := key64Lo k
    let kHi := key64Hi k
    let v := v ||| (0 : UInt32)
    let rLim := rLim ||| (0 : UInt32)
    let cSnap := cSnap ||| (0 : UInt32)
    let epoch := epoch ||| (0 : UInt32)
    let ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩ := m
    let homeIdx := hash64 k &&& mask
    let slotIdx := probeFindSlotLoop keysLo keysHi stamps mask epoch kLo kHi homeIdx maxProbe.toNat homeIdx
    let s := slotIdx.toNat
    { keysLo   := keysLo.setIfInBounds s kLo
      keysHi   := keysHi.setIfInBounds s kHi
      vals     := vals.setIfInBounds s v
      reqLim   := reqLim.setIfInBounds s rLim
      caps     := caps.setIfInBounds s cSnap
      stamps   := stamps.setIfInBounds s epoch
      mask
      maxProbe }

/-- Fast intra-session insert (touches ONLY unboxed `keysLo`/`keysHi`/`vals`/`stamps` — zero malloc!). -/
def insertSession (m : EpochMap64) (k : UInt64) (v epoch : UInt32) : EpochMap64 :=
  if epoch == (0 : UInt32) || Nat.beq m.keysLo.size 0 then m
  else
    let k := k &&& keyMask63
    let kLo := key64Lo k
    let kHi := key64Hi k
    let v := v ||| (0 : UInt32)
    let epoch := epoch ||| (0 : UInt32)
    let ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩ := m
    let homeIdx := hash64 k &&& mask
    let slotIdx := probeFindSlotLoop keysLo keysHi stamps mask epoch kLo kHi homeIdx maxProbe.toNat homeIdx
    let s := slotIdx.toNat
    { keysLo   := keysLo.setIfInBounds s kLo
      keysHi   := keysHi.setIfInBounds s kHi
      vals     := vals.setIfInBounds s v
      reqLim
      caps
      stamps   := stamps.setIfInBounds s epoch
      mask
      maxProbe }

/-- Linearly zero `stamps` in-place (called ONLY on `maxEpoch32` wraparound). -/
def clearStamps (m : EpochMap64) : EpochMap64 :=
  let ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩ := m
  { keysLo, keysHi, vals, reqLim, caps, stamps := clearArray32 stamps, mask, maxProbe }

/-! ### Specification invariants for Track 3 (`IxCK.ConIx.Verify.EpochTable`) -/

def WellFormed (m : EpochMap64) : Prop :=
  0 < m.keysLo.size ∧
  m.keysHi.size = m.keysLo.size ∧
  m.vals.size = m.keysLo.size ∧
  m.reqLim.size = m.keysLo.size ∧
  m.caps.size = m.keysLo.size ∧
  m.stamps.size = m.keysLo.size ∧
  m.mask.toNat + 1 = m.keysLo.size

def StampsBounded (m : EpochMap64) (epoch : UInt32) : Prop :=
  ∀ i : Nat, i < m.stamps.size → (m.stamps[i]!).toNat ≤ epoch.toNat

def Inv (P : UInt64 → UInt32 → UInt32 → UInt32 → Prop)
    (m : EpochMap64) (epoch : UInt32) : Prop :=
  WellFormed m ∧
  StampsBounded m epoch ∧
  ∀ i : Nat, i < m.keysLo.size →
    m.stamps[i]! = epoch →
    P (key64Join m.keysLo[i]! m.keysHi[i]!) m.vals[i]! m.reqLim[i]! m.caps[i]!

end EpochMap64

/-! ## Epoch advancement helper (O(1) normal path, safe wraparound) -/

/-- Advance `curEpoch` in `O(1)`: returns `(curEpoch + 1, false)` unless `curEpoch == maxEpoch32`,
in which case it returns `(initEpoch32, true)` signaling the caller to call `clearStamps` once. -/
@[inline] def nextEpoch (curEpoch : UInt32) : UInt32 × Bool :=
  if curEpoch == maxEpoch32 then (initEpoch32, true)
  else (curEpoch + (1 : UInt32), false)

/-! ## Phase-A `EnvHashMap64` & `ShardedEnvMap64` (`FieldTag`-isolated from `PhaseB`) -/

def emptyKey64Nat : Nat := 0x7FFFFFFFFFFFFFFF
def notFound32Nat : Nat := 0xFFFFFFFF

/-- Growable Phase-A `UInt64 → UInt32` hash map backed by `Array Nat` (`FieldTag`
isolated from Phase-B `.packed .w64`/`.w32` epoch maps). -/
structure EnvHashMap64 where
  keys   : Array Nat
  vals   : Array Nat
  len    : UInt32
  cap    : UInt32
  mask   : UInt32
  envTag : Bool := true
  deriving Inhabited

namespace EnvHashMap64

def empty (cap : Nat := 64) : EnvHashMap64 :=
  let c := roundUpPow2 cap 8 4194304
  let c32 := UInt32.ofNat c
  { keys   := mkEnvFillNat c emptyKey64Nat
    vals   := mkEnvFillNat c notFound32Nat
    len    := (0 : UInt32)
    cap    := c32
    mask   := c32 - (1 : UInt32)
    envTag := true }

def probeGetLoop (mask : UInt32) (kNat : Nat) (keys vals : Array Nat) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let cur := keys.getD i emptyKey64Nat
    if Nat.beq cur emptyKey64Nat then notFound32
    else if Nat.beq cur kNat then (UInt32.ofNat (vals.getD i notFound32Nat)) ||| (0 : UInt32)
    else probeGetLoop mask kNat keys vals fuel ((idx + (1 : UInt32)) &&& mask)

@[inline] def getRaw (m : EnvHashMap64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 || m.cap == (0 : UInt32) then notFound32
  else
    let k := k &&& keyMask63
    let idx := hash64 k &&& m.mask
    (probeGetLoop m.mask k.toNat m.keys m.vals m.cap.toNat idx) ||| (0 : UInt32)

def probeInsertLoop (mask cap : UInt32) (kNat vNat : Nat) (keys vals : Array Nat) :
    Nat → UInt32 → UInt32 → EnvHashMap64
  | 0, _, len => { keys, vals, len, cap, mask, envTag := true }
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let cur := keys.getD i emptyKey64Nat
    if Nat.beq cur emptyKey64Nat then
      { keys := keys.setIfInBounds i kNat
        vals := vals.setIfInBounds i vNat
        len := len + (1 : UInt32), cap, mask, envTag := true }
    else if Nat.beq cur kNat then
      { keys, vals := vals.setIfInBounds i vNat, len, cap, mask, envTag := true }
    else
      probeInsertLoop mask cap kNat vNat keys vals fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldCap newCap newMask : UInt32) (oldKeys oldVals : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → UInt32 → EnvHashMap64
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask, envTag := true }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap.toNat i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask, envTag := true }
    else
      let kNat := oldKeys.getD i emptyKey64Nat
      if Nat.beq kNat emptyKey64Nat then
        rehashLoop oldCap newCap newMask oldKeys oldVals fuel (i + 1) nkeys nvals nlen
      else
        let vNat := oldVals.getD i 0
        let idx := hash64 (UInt64.ofNat kNat) &&& newMask
        let ⟨nk', nv', nl', _, _, _⟩ :=
          probeInsertLoop newMask newCap kNat vNat nkeys nvals newCap.toNat idx nlen
        rehashLoop oldCap newCap newMask oldKeys oldVals fuel (i + 1) nk' nv' nl'

def rehash (m : EnvHashMap64) : EnvHashMap64 :=
  let ⟨oldKeys, oldVals, _, oldCap, _, _⟩ := m
  let newCap : UInt32 := oldCap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let nkeys := mkEnvFillNat newCap.toNat emptyKey64Nat
  let nvals := mkEnvFillNat newCap.toNat notFound32Nat
  rehashLoop oldCap newCap newMask oldKeys oldVals oldCap.toNat 0 nkeys nvals (0 : UInt32)

def insert (m : EnvHashMap64) (k : UInt64) (v : UInt32) : EnvHashMap64 :=
  let k := k &&& keyMask63
  if k == emptyKey64 then m
  else
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨keys, vals, len, cap, mask, _⟩ := m1
    let idx := hash64 k &&& mask
    probeInsertLoop mask cap k.toNat v.toNat keys vals cap.toNat idx len

end EnvHashMap64

/-- 32-shard Phase-A hash map keeping every individual shard well below `IxCC`'s
single-cell cap even on full Mathlib. -/
structure ShardedEnvMap64 where
  shards : Array EnvHashMap64
  deriving Inhabited

namespace ShardedEnvMap64

def mkShardsLoop (shardCap : Nat) : Nat → Array EnvHashMap64 → Array EnvHashMap64
  | 0, acc => acc
  | n + 1, acc => mkShardsLoop shardCap n (acc.push (EnvHashMap64.empty shardCap))

def empty (shardCap : Nat := 64) : ShardedEnvMap64 :=
  { shards := mkShardsLoop shardCap 32 (Array.emptyWithCapacity 33) }

@[inline] def shardIdx (k : UInt64) : Nat :=
  (hash64 (k &&& keyMask63) >>> (27 : UInt32)).toNat

def emptyPlaceholder : EnvHashMap64 :=
  { keys := envEmptyNat 0 0
    vals := envEmptyNat 0 1
    len := (0 : UInt32)
    cap := (0 : UInt32)
    mask := (0 : UInt32)
    envTag := true }

@[inline] def getRaw (m : ShardedEnvMap64) (k : UInt64) : UInt32 :=
  let k := k &&& keyMask63
  if k == emptyKey64 then notFound32
  else
    let sh := m.shards.getD (shardIdx k) emptyPlaceholder
    (if sh.cap == (0 : UInt32) then notFound32 else sh.getRaw k) ||| (0 : UInt32)

def insert (m : ShardedEnvMap64) (k : UInt64) (v : UInt32) : ShardedEnvMap64 :=
  let k := k &&& keyMask63
  if k == emptyKey64 then m
  else
    let ⟨shards⟩ := m
    let si := shardIdx k
    let sh := shards.getD si emptyPlaceholder
    let cleared := shards.setIfInBounds si emptyPlaceholder
    let sh' := if sh.cap == (0 : UInt32) then (EnvHashMap64.empty 64).insert k v else sh.insert k v
    { shards := cleared.setIfInBounds si sh' }

end ShardedEnvMap64

end Ix.ConIx
