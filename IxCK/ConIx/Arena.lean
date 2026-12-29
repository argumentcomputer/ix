module

public import IxCK.ConIx.Table
public import IxCK.Address.Core
public import IxCK.Kernel.Checker.NativeTypes

@[expose] public section

/-!
# Two-Tier `.packed .w32` SoA Handle Arena (`IxCK.ConIx.Arena`)

Implements the exact two-tier handle arena of `ConIx-KHM` (`con-ix-06-design.md` §2.1):
* **Tier 1 (`PhaseA`, `bit 29 = 0`, `mprotect(PROT_READ)`-sealed):**
  - `EnvLevelSoA` (universe levels, `0 = .zero`)
  - `EnvExprSoA`: `24 B/node` (`6 × Array UInt32`: `info`, `arg0`, `arg1`, `hash32`,
    `bvarMaskLo`, `bvarMaskHi`) paged in `2^22`-node pages (`16 MiB`/column)
  - `ConstSoA`: `40 B/const` (`10 × Array UInt32`: `meta0`, `typeId`, `valOrOff`,
    `aux0`, `aux1`, `declLimit`, `npMaskLo`, `npMaskHi`, `maxDepKey`, `capsSnap`)
    plus compact flat `RecRuleSoA` and `ProjTableSoA` auxiliary tables
  - `TaskPermSoA`: `24 B/task` (`6 × Array UInt32`) holding namespace-ordered task
    metadata and `.thm` lazy proof byte slices inside `sharedInputBase`
* **Tier 2 (`PhaseB`, `bit 29 = 1`, per-worker bump tier):**
  - `ScratchLevelSoA` + `ScratchExprSoA`: fixed-capacity pre-allocated `.packed .w32`
    columns mutated in-place via `Array.setIfInBounds` + `EpochMap64` local hash-cons
  - `O(1)` session reset via bump-cursor stores (zero `free`, zero `memset`)
* **Specification / Verification Hooks (`toLevel`, `toExpr`, `toHExpr`, `wellFormed`):**
  Clean bridge to `Ix.Kernel.{Level, Expr, HExpr}` for Track 3 (`con-ix-verify-zfc`)
  without importing any `modelModule`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Level Expr HExpr Key Role Literal BinderMeta LetMeta PropWhen)

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

abbrev LevelId := UInt32
abbrev ExprId  := UInt32
abbrev ConstId := UInt32

/-! ## Pinned role `ConstId` slots (`0..63`, user declarations `≥ 64`) -/

def cidNat           : ConstId := 0
def cidNatZero       : ConstId := 1
def cidNatSucc       : ConstId := 2
def cidNatRec        : ConstId := 3
def cidBool          : ConstId := 4
def cidBoolFalse     : ConstId := 5
def cidBoolTrue      : ConstId := 6
def cidBoolRec       : ConstId := 7
def cidEq            : ConstId := 8
def cidEqRefl        : ConstId := 9
def cidEqRec         : ConstId := 10
def cidPUnit         : ConstId := 11
def cidPUnitUnit     : ConstId := 12
def cidPUnitRec      : ConstId := 13
def cidEmpty         : ConstId := 14
def cidEmptyRec      : ConstId := 15
def cidFalse         : ConstId := 16
def cidFalseRec      : ConstId := 17
def cidQuot          : ConstId := 18
def cidQuotMk        : ConstId := 19
def cidQuotLift      : ConstId := 20
def cidQuotInd       : ConstId := 21
def cidQuotSound     : ConstId := 22
def cidNatPred       : ConstId := 23
def cidNatAdd        : ConstId := 24
def cidNatSub        : ConstId := 25
def cidNatMul        : ConstId := 26
def cidNatPow        : ConstId := 27
def cidNatBeq        : ConstId := 28
def cidNatBle        : ConstId := 29
def cidNatDiv        : ConstId := 30
def cidNatMod        : ConstId := 31
def cidNatGcd        : ConstId := 32
def cidNatLand       : ConstId := 33
def cidNatLor        : ConstId := 34
def cidNatXor        : ConstId := 35
def cidNatShiftLeft  : ConstId := 36
def cidNatShiftRight : ConstId := 37
def cidString        : ConstId := 38
def cidStringOfList  : ConstId := 39
def cidList          : ConstId := 40
def cidListNil       : ConstId := 41
def cidListCons      : ConstId := 42
def cidChar          : ConstId := 43
def cidCharOfNat     : ConstId := 44
def cidAnd           : ConstId := 45
def cidAndIntro      : ConstId := 46
def cidAndRec        : ConstId := 47
def cidPropext       : ConstId := 48
def cidChoice        : ConstId := 49
def cidFirstUser     : ConstId := 64

/-- Compact table backing `cidToRole?` (`0..49`), avoiding a 50-branch `Nat.decEq` cascade. -/
def cidToRoleTable : Array Role :=
  #[.nat, .natZero, .natSucc, .natRec,
    .bool, .boolFalse, .boolTrue, .boolRec,
    .eq, .eqRefl, .eqRec,
    .punit, .punitUnit, .punitRec,
    .empty, .emptyRec,
    .false, .falseRec,
    .quot, .quotMk, .quotLift, .quotInd, .quotSound,
    .natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle,
    .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight,
    .string, .stringOfList, .list, .listNil, .listCons, .char, .charOfNat,
    .and, .andIntro, .andRec, .propext, .choice]

/-- Map a pinned `ConstId` (`0..49`) to its `Ix.Kernel.Role` (for Track 2/3 interop). -/
def cidToRole? (cid : ConstId) : Option Role :=
  let n := cid.toNat
  if Nat.blt n 50 then some (cidToRoleTable.getD n .nat) else none

/-- Map an `Ix.Kernel.Role` to its pinned `ConstId` slot (`0..49`), if pinned.
Uses `Role.toIdx` arithmetic ranges instead of a 108-constructor `Role.casesOn` match. -/
def roleToCid? (r : Role) : Option ConstId :=
  let i := r.toIdx
  if Nat.ble i 17 then some (UInt32.ofNat i)
  else if Nat.ble 20 i && Nat.ble i 22 then some (UInt32.ofNat (25 + i))
  else if Nat.ble 29 i && Nat.ble i 31 then some (UInt32.ofNat (11 + i))
  else if Nat.ble 32 i && Nat.ble i 36 then some (UInt32.ofNat (i - 14))
  else if Nat.ble 37 i && Nat.ble i 38 then some (UInt32.ofNat (i + 1))
  else if Nat.ble 39 i && Nat.ble i 40 then some (UInt32.ofNat (i + 4))
  else if Nat.ble 41 i && Nat.ble i 55 then some (UInt32.ofNat (i - 18))
  else if Nat.ble 56 i && Nat.ble i 57 then some (UInt32.ofNat (i - 8))
  else none

/-- Index `0..14` of an accelerated `Nat` op `ConstId`, or `notFound32`. -/
@[inline] def natOpIdxOfCid (cid : ConstId) : UInt32 :=
  if u32Le cidNatPred cid && u32Le cid cidNatShiftRight then cid - cidNatPred
  else notFound32

/-! ## Compact 8-bit `PropWhen` encoding (`pwCode8` in `info[8..15]`)

Encodes 100% of `never`, `always`, 1-parameter `ifAllZero [p]` (`p < 128`), and
2-parameter `ifAllZero [p, q]` (`0 ≤ p < q < 16`) losslessly in 8 bits:
* `0`       : `pwCodeUnknown` (unvalidated / non-binder)
* `1`       : `pwCodeNever`   (`PropWhen.never`)
* `2`       : `pwCodeAlways`  (`PropWhen.ifAllZero []`)
* `3..130`  : `ifAllZero [p]` (`p = code - 3 ∈ 0..127`)
* `131..250`: `ifAllZero [p, q]` (`0 ≤ p < q < 16`, lexicographic pair index)
* `255`     : `pwCodeOverflow` (≥ 3 params or out-of-range param → safe fallback)
-/

def pwCodeUnknown  : UInt32 := 0
def pwCodeNever    : UInt32 := 1
def pwCodeAlways   : UInt32 := 2
def pwCodeOneBase  : UInt32 := 3
def pwCodeTwoBase  : UInt32 := 131
def pwCodeOverflow : UInt32 := 255

/-- Compute lexicographic index in `0..119` for `0 ≤ p < q < 16`. -/
@[inline] def encodePair16 (p q : UInt32) : UInt32 :=
  -- sum_{i=0}^{p-1} (15 - i) = p * (31 - p) / 2
  let base := (p * ((31 : UInt32) - p)) >>> (1 : UInt32)
  base + (q - p - (1 : UInt32))

def decodePair16Loop : Nat → UInt32 → UInt32 → UInt32 × UInt32
  | 0, p, rem => (p, p + (1 : UInt32) + rem)
  | fuel + 1, p, rem =>
    let rowLen := (15 : UInt32) - p
    if u32Lt rem rowLen then (p, p + (1 : UInt32) + rem)
    else decodePair16Loop fuel (p + (1 : UInt32)) (rem - rowLen)

@[inline] def decodePair16 (idx : UInt32) : UInt32 × UInt32 :=
  decodePair16Loop 16 (0 : UInt32) idx

@[inline] def pwCodeOfOne (p : UInt32) : UInt32 :=
  if u32Lt p (128 : UInt32) then pwCodeOneBase + p else pwCodeOverflow

@[inline] def pwCodeOfTwo (p q : UInt32) : UInt32 :=
  if p == q then pwCodeOfOne p
  else
    let lo := u32Min p q
    let hi := u32Max p q
    if u32Lt hi (16 : UInt32) then pwCodeTwoBase + encodePair16 lo hi
    else pwCodeOverflow

/-- Encode an `Ix.Kernel.PropWhen` into an 8-bit `pwCode8` (lossless for ≤ 2 small params). -/
def encodePwCode8 (pw : PropWhen) : UInt32 :=
  match pw.toList? with
  | none => pwCodeNever
  | some [] => pwCodeAlways
  | some [p] =>
    if Nat.blt p 128 then pwCodeOneBase + UInt32.ofNat p else pwCodeOverflow
  | some [p, q] =>
    if Nat.blt p 16 && Nat.blt q 16 then
      pwCodeOfTwo (UInt32.ofNat p) (UInt32.ofNat q)
    else pwCodeOverflow
  | some _ => pwCodeOverflow

/-- Decode a validated 8-bit `pwCode8` back to `Ix.Kernel.PropWhen` (for `toExpr`/`toHExpr`). -/
def decodePwCode8 (code : UInt32) : PropWhen :=
  if code == pwCodeNever then PropWhen.never
  else if code == pwCodeAlways then PropWhen.ifAllZero []
  else if u32Le pwCodeOneBase code && u32Lt code pwCodeTwoBase then
    PropWhen.ifAllZero [(code - pwCodeOneBase).toNat]
  else if u32Le pwCodeTwoBase code && u32Lt code (251 : UInt32) then
    let (p, q) := decodePair16 (code - pwCodeTwoBase)
    PropWhen.ifAllZero [p.toNat, q.toNat]
  else PropWhen.never

/-- Whether `code` is a valid, non-overflow, non-unknown `PropWhen` code. -/
@[inline] def pwCodeValid (code : UInt32) : Bool :=
  code != pwCodeUnknown && u32Lt code (251 : UInt32)

/-- Intersection of two `pwCode8` zero-sets (matches `PropWhen.inter` for `Level.max`). -/
def pwCodeInter (a b : UInt32) : UInt32 :=
  if a == pwCodeNever || b == pwCodeNever then pwCodeNever
  else if a == pwCodeAlways then b
  else if b == pwCodeAlways then a
  else if a == b then a
  else if !pwCodeValid a || !pwCodeValid b then pwCodeOverflow
  else
    let aIsOne := u32Lt a pwCodeTwoBase
    let bIsOne := u32Lt b pwCodeTwoBase
    if aIsOne && bIsOne then
      pwCodeOfTwo (a - pwCodeOneBase) (b - pwCodeOneBase)
    else if aIsOne && !bIsOne then
      let p := a - pwCodeOneBase
      let (q1, q2) := decodePair16 (b - pwCodeTwoBase)
      if p == q1 || p == q2 then b else pwCodeOverflow
    else if !aIsOne && bIsOne then
      let (p1, p2) := decodePair16 (a - pwCodeTwoBase)
      let q := b - pwCodeOneBase
      if q == p1 || q == p2 then a else pwCodeOverflow
    else
      pwCodeOverflow

/-! ## Universe Level SoA (`EnvLevelSoA` + `ScratchLevelSoA`) -/

def ltagZero  : UInt32 := 0
def ltagSucc  : UInt32 := 1
def ltagMax   : UInt32 := 2
def ltagIMax  : UInt32 := 3
def ltagParam : UInt32 := 4

def lflagHasParam   : UInt32 := 1
def lflagAlwaysZero : UInt32 := 2
def lflagNeverZero  : UInt32 := 4

@[inline] def packLvlInfo (tag flags : UInt32) : UInt32 :=
  (tag &&& (0x0F : UInt32)) ||| ((flags &&& (0x0F : UInt32)) <<< (4 : UInt32))

@[inline] def lvlInfoTag (w : UInt32) : UInt32 := w &&& (0x0F : UInt32)
@[inline] def lvlInfoFlags (w : UInt32) : UInt32 := (w >>> (4 : UInt32)) &&& (0x0F : UInt32)

@[inline] def packLvlFlags (hp az nz : Bool) : UInt32 :=
  (if hp then lflagHasParam else (0 : UInt32)) |||
  (if az then lflagAlwaysZero else (0 : UInt32)) |||
  (if nz then lflagNeverZero else (0 : UInt32))

/-- Immutable `PhaseA` universe level SoA (`bit 29 = 0`, index `0 = .zero`). -/
structure EnvLevelSoA where
  info : Array UInt32
  arg0 : Array UInt32
  arg1 : Array UInt32
  hc   : EnvHashMap64
  deriving Inhabited

namespace EnvLevelSoA

def empty (cap : Nat := 64) : EnvLevelSoA :=
  let c := if Nat.blt cap 8 then 8 else cap
  let info := (envEmptyU32 c).push (packLvlInfo ltagZero lflagAlwaysZero)
  let arg0 := (envEmptyU32 c).push (0 : UInt32)
  let arg1 := (envEmptyU32 c).push (0 : UInt32)
  let hc := (EnvHashMap64.empty 64).insert (packTagPair29 (0 : UInt8) 0 0) (0 : UInt32)
  { info, arg0, arg1, hc }

@[inline] def size (a : EnvLevelSoA) : Nat := a.info.size
@[inline] def infoAt (a : EnvLevelSoA) (i : Nat) : UInt32 := (a.info.getD i (0 : UInt32)) ||| (0 : UInt32)
@[inline] def arg0At (a : EnvLevelSoA) (i : Nat) : UInt32 := (a.arg0.getD i (0 : UInt32)) ||| (0 : UInt32)
@[inline] def arg1At (a : EnvLevelSoA) (i : Nat) : UInt32 := (a.arg1.getD i (0 : UInt32)) ||| (0 : UInt32)
@[inline] def tagAt (a : EnvLevelSoA) (i : Nat) : UInt32 := lvlInfoTag (a.infoAt i)
@[inline] def flagsAt (a : EnvLevelSoA) (i : Nat) : UInt32 := lvlInfoFlags (a.infoAt i)
@[inline] def isAlwaysZeroAt (a : EnvLevelSoA) (i : Nat) : Bool := (a.flagsAt i &&& lflagAlwaysZero) != (0 : UInt32)
@[inline] def isNeverZeroAt (a : EnvLevelSoA) (i : Nat) : Bool := (a.flagsAt i &&& lflagNeverZero) != (0 : UInt32)
@[inline] def hasParamAt (a : EnvLevelSoA) (i : Nat) : Bool := (a.flagsAt i &&& lflagHasParam) != (0 : UInt32)

def internRaw (a : EnvLevelSoA) (tag x y flags : UInt32) : EnvLevelSoA × LevelId :=
  let ⟨info, arg0, arg1, hc⟩ := a
  let tag := tag &&& (0x0F : UInt32)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let flags := flags &&& (0x0F : UInt32)
  let exact := ((x ||| y) &&& (0xE0000000 : UInt32)) == (0 : UInt32)
  if exact then
    let key := packTagPair29 tag.toUInt8 x y
    let hit := hc.getRaw key
    if hit != notFound32 && Nat.blt hit.toNat info.size &&
        lvlInfoTag ((info.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == tag &&
        ((arg0.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == x &&
        ((arg1.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == y then
      (⟨info, arg0, arg1, hc⟩, hit)
    else if !Nat.blt (info.size + 1) maxPhaseAHandles then (⟨info, arg0, arg1, hc⟩, fallbackSentinel32)
    else
      let id := UInt32.ofNat info.size
      let hc' := if hit == notFound32 then hc.insert key id else hc
      (⟨info.push (packLvlInfo tag flags), arg0.push x, arg1.push y, hc'⟩, id)
  else if !Nat.blt (info.size + 1) maxPhaseAHandles then (⟨info, arg0, arg1, hc⟩, fallbackSentinel32)
  else
    let id := UInt32.ofNat info.size
    (⟨info.push (packLvlInfo tag flags), arg0.push x, arg1.push y, hc⟩, id)

@[inline] def mkZero (a : EnvLevelSoA) : EnvLevelSoA × LevelId := (a, 0)

@[inline] def mkSucc (a : EnvLevelSoA) (u : LevelId) : EnvLevelSoA × LevelId :=
  a.internRaw ltagSucc u 0 ((a.flagsAt u.toNat &&& lflagHasParam) ||| lflagNeverZero)

@[inline] def mkParam (a : EnvLevelSoA) (p : UInt32) : EnvLevelSoA × LevelId :=
  a.internRaw ltagParam p 0 lflagHasParam

def mkMaxCore : Nat → EnvLevelSoA → LevelId → LevelId → EnvLevelSoA × LevelId
  | 0, a, u, v =>
    let fu := a.flagsAt u.toNat
    let fv := a.flagsAt v.toNat
    let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
    a.internRaw ltagMax u v fl
  | fuel + 1, a, u, v =>
    if u == v then (a, u)
    else if a.isAlwaysZeroAt u.toNat then (a, v)
    else if a.isAlwaysZeroAt v.toNat then (a, u)
    else if a.tagAt u.toNat == ltagSucc && a.tagAt v.toNat == ltagSucc then
      let (a1, m) := mkMaxCore fuel a (a.arg0At u.toNat) (a.arg0At v.toNat)
      if isSentinel32 m then (a1, m) else a1.mkSucc m
    else
      let fu := a.flagsAt u.toNat
      let fv := a.flagsAt v.toNat
      let fl := (fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)
      a.internRaw ltagMax u v fl

@[inline] def mkMax (a : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  mkMaxCore 64 a u v

def mkIMax (a : EnvLevelSoA) (u v : LevelId) : EnvLevelSoA × LevelId :=
  if a.isAlwaysZeroAt v.toNat then (a, 0)
  else if a.isNeverZeroAt v.toNat then a.mkMax u v
  else if a.isAlwaysZeroAt u.toNat then (a, v)
  else if a.tagAt u.toNat == ltagSucc && a.isAlwaysZeroAt (a.arg0At u.toNat).toNat then (a, v)
  else if u == v then (a, u)
  else
    let fl := (a.flagsAt u.toNat ||| a.flagsAt v.toNat) &&& lflagHasParam
    a.internRaw ltagIMax u v fl

/-- Intern an `Ix.Kernel.Level` into `PhaseA` `EnvLevelSoA`. -/
def internLevel (a : EnvLevelSoA) : Level → EnvLevelSoA × LevelId
  | .zero => (a, 0)
  | .param p => a.mkParam (UInt32.ofNat p)
  | .succ u =>
    let (a1, iu) := a.internLevel u
    if isSentinel32 iu then (a1, iu) else a1.mkSucc iu
  | .max u v =>
    let (a1, iu) := a.internLevel u
    if isSentinel32 iu then (a1, iu)
    else
      let (a2, iv) := a1.internLevel v
      if isSentinel32 iv then (a2, iv) else a2.mkMax iu iv
  | .imax u v =>
    let (a1, iu) := a.internLevel u
    if isSentinel32 iu then (a1, iu)
    else
      let (a2, iv) := a1.internLevel v
      if isSentinel32 iv then (a2, iv) else a2.mkIMax iu iv

end EnvLevelSoA

/-- Fixed-capacity per-worker `PhaseB` scratch level bump SoA (`bit 29 = 1` handles,
`O(1)` reset via `count := 0`). -/
structure ScratchLevelSoA where
  info  : Array UInt32
  arg0  : Array UInt32
  arg1  : Array UInt32
  count : UInt32
  cap   : UInt32
  hc    : EpochMap64
  deriving Inhabited

namespace ScratchLevelSoA

def empty (cap : Nat := 16384) : ScratchLevelSoA :=
  let c := if Nat.blt cap 64 then 64 else cap
  { info  := mkFill32 c (0 : UInt32)
    arg0  := mkFill32 c (0 : UInt32)
    arg1  := mkFill32 c (0 : UInt32)
    count := (0 : UInt32)
    cap   := UInt32.ofNat c
    hc    := EpochMap64.empty (roundUpPow2 (c * 2) 128 65536) 8 }

@[inline] def resetBump (s : ScratchLevelSoA) : ScratchLevelSoA :=
  { s with count := (0 : UInt32) }

@[inline] def clearStamps (s : ScratchLevelSoA) : ScratchLevelSoA :=
  let inf := s.info; let a0 := s.arg0; let a1 := s.arg1
  let cnt := s.count; let cap := s.cap; let hc := s.hc
  ⟨inf, a0, a1, cnt, cap, hc.clearStamps⟩

@[inline] def needsReset (s : ScratchLevelSoA) : Bool :=
  u32Le ((s.cap * (3 : UInt32)) >>> (2 : UInt32)) s.count

@[inline] def infoAt (s : ScratchLevelSoA) (locIdx : Nat) : UInt32 :=
  (s.info.getD locIdx (0 : UInt32)) ||| (0 : UInt32)

@[inline] def arg0At (s : ScratchLevelSoA) (locIdx : Nat) : UInt32 :=
  (s.arg0.getD locIdx (0 : UInt32)) ||| (0 : UInt32)

@[inline] def arg1At (s : ScratchLevelSoA) (locIdx : Nat) : UInt32 :=
  (s.arg1.getD locIdx (0 : UInt32)) ||| (0 : UInt32)

@[inline] def tagAt (s : ScratchLevelSoA) (locIdx : Nat) : UInt32 :=
  lvlInfoTag (s.infoAt locIdx)

@[inline] def flagsAt (s : ScratchLevelSoA) (locIdx : Nat) : UInt32 :=
  lvlInfoFlags (s.infoAt locIdx)

def internRaw (s : ScratchLevelSoA) (tag x y flags epoch : UInt32) : ScratchLevelSoA × LevelId :=
  let tag := tag &&& (0x0F : UInt32)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let flags := flags &&& (0x0F : UInt32)
  let key := packTagPair30 tag.toUInt8 x y
  let hit := s.hc.getSessionRaw key epoch
  if hit != notFound32 && isScratchHandle hit then
    let li := scratchIndex hit
    if Nat.blt li s.count.toNat &&
        s.tagAt li == tag && s.arg0At li == x && s.arg1At li == y then
      (s, hit)
    else if u32Le s.cap s.count then (s, fallbackSentinel32)
    else
      let idx := s.count.toNat
      let id := mkScratchHandle idx
      let ⟨info, arg0, arg1, count, cap, hc⟩ := s
      (⟨info.setIfInBounds idx (packLvlInfo tag flags),
        arg0.setIfInBounds idx x,
        arg1.setIfInBounds idx y,
        count + (1 : UInt32), cap, hc⟩, id)
  else if u32Le s.cap s.count then (s, fallbackSentinel32)
  else
    let idx := s.count.toNat
    let id := mkScratchHandle idx
    let ⟨info, arg0, arg1, count, cap, hc⟩ := s
    let hc' := hc.insertSession key id epoch
    (⟨info.setIfInBounds idx (packLvlInfo tag flags),
      arg0.setIfInBounds idx x,
      arg1.setIfInBounds idx y,
      count + (1 : UInt32), cap, hc'⟩, id)

end ScratchLevelSoA

/-! ## Expression Tags & `info : UInt32` Packed Metadata (`24 B/node` SoA) -/

def etagBVar    : UInt32 := 0
def etagFVar    : UInt32 := 1
def etagSort    : UInt32 := 2
def etagConst   : UInt32 := 3
def etagApp     : UInt32 := 4
def etagLam     : UInt32 := 5
def etagForallE : UInt32 := 6
def etagLetE    : UInt32 := 7
def etagNatImm  : UInt32 := 8
def etagNatBig  : UInt32 := 9
def etagStrLit  : UInt32 := 10
def etagProj    : UInt32 := 11
def etagConst0  : UInt32 := 12
def etagConst1  : UInt32 := 13

def infoFlagHasFVar     : UInt32 := 0x00000010
def infoFlagHasLP       : UInt32 := 0x00000020
def infoFlagHasLetProj  : UInt32 := 0x00000040
def infoFlagIsProofFast : UInt32 := 0x00000080

def bvarSat16 : UInt32 := 65535

@[inline] def satU16 (n : Nat) : UInt32 :=
  if Nat.ble 65535 n then bvarSat16 else UInt32.ofNat n

@[inline] def satSucc16 (n : Nat) : UInt32 :=
  if Nat.ble 65535 (n + 1) then bvarSat16 else UInt32.ofNat (n + 1)

/-- Sticky decrement for 16-bit `bvarBound`: `65535` never decays under binders. -/
@[inline] def satPred16 (b : UInt32) : UInt32 :=
  if b == bvarSat16 then bvarSat16
  else if b == (0 : UInt32) then (0 : UInt32)
  else b - (1 : UInt32)

@[inline] def packInfo (etag : UInt32) (hasFVar hasLP hasLetProj isProofFast : Bool)
    (pwCode8 bvarBound16 : UInt32) : UInt32 :=
  (etag &&& (0x0F : UInt32)) |||
  (if hasFVar then infoFlagHasFVar else (0 : UInt32)) |||
  (if hasLP then infoFlagHasLP else (0 : UInt32)) |||
  (if hasLetProj then infoFlagHasLetProj else (0 : UInt32)) |||
  (if isProofFast then infoFlagIsProofFast else (0 : UInt32)) |||
  ((pwCode8 &&& (0xFF : UInt32)) <<< (8 : UInt32)) |||
  ((bvarBound16 &&& (0xFFFF : UInt32)) <<< (16 : UInt32))

@[inline] def infoTag (w : UInt32) : UInt32 := w &&& (0x0F : UInt32)
@[inline] def infoHasFVar (w : UInt32) : Bool := (w &&& infoFlagHasFVar) != (0 : UInt32)
@[inline] def infoHasLP (w : UInt32) : Bool := (w &&& infoFlagHasLP) != (0 : UInt32)
@[inline] def infoHasLetProj (w : UInt32) : Bool := (w &&& infoFlagHasLetProj) != (0 : UInt32)
@[inline] def infoIsProofFast (w : UInt32) : Bool := (w &&& infoFlagIsProofFast) != (0 : UInt32)
@[inline] def infoPwCode (w : UInt32) : UInt32 := (w >>> (8 : UInt32)) &&& (0xFF : UInt32)
@[inline] def infoBVarBound (w : UInt32) : UInt32 := w >>> (16 : UInt32)

@[inline] def isConstTag (t : UInt32) : Bool :=
  t == etagConst || t == etagConst0 || t == etagConst1

@[inline] def isBinderTag (t : UInt32) : Bool :=
  t == etagLam || t == etagForallE

@[inline] def isNatTag (t : UInt32) : Bool :=
  t == etagNatImm || t == etagNatBig

/-- Pack a `(start, len)` level-slice descriptor into one `UInt32` (`start < 2^26`, `len < 64`). -/
@[inline] def packLvlSlice (start len : Nat) : UInt32 :=
  if Nat.blt start 0x03FFFFFF && Nat.blt len 64 then
    ((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start
  else fallbackSentinel32

@[inline] def lvlSliceStart (p : UInt32) : Nat := (p &&& (0x03FFFFFF : UInt32)).toNat
@[inline] def lvlSliceLen (p : UInt32) : Nat := (p >>> (26 : UInt32)).toNat

/-- Sticky bit-63 binder mask shift (identical to `Mask.downMask32`). -/
@[inline] def shiftBinderMask32 (lo hi : UInt32) : UInt32 × UInt32 :=
  let lo' := (lo >>> (1 : UInt32)) ||| ((hi &&& (1 : UInt32)) <<< (31 : UInt32))
  let hi' := (hi >>> (1 : UInt32)) ||| (hi &&& (0x80000000 : UInt32))
  (lo', hi')

/-- Single `bvar idx` bit in the split 64-bit `(lo, hi)` loose-`BVar` support mask. -/
@[inline] def singleBVarMask32 (idx : Nat) : UInt32 × UInt32 :=
  if Nat.blt idx 32 then ((1 : UInt32) <<< UInt32.ofNat idx, (0 : UInt32))
  else if Nat.blt idx 63 then ((0 : UInt32), (1 : UInt32) <<< UInt32.ofNat (idx - 32))
  else ((0 : UInt32), (0x80000000 : UInt32))

/-! ## `24 B/node` Paged `EnvExprSoA` (`PhaseA`, `2^22` nodes/page) -/

def exprPageShift : UInt32 := 22
def exprPageSize  : Nat    := 4194304
def exprPageMask  : UInt32 := 0x3FFFFF

/-- One `24 B/node` (`6 × Array UInt32`) expression page in `PhaseA` (`EnvExprSoA`). -/
structure EnvExprPage where
  info       : Array UInt32
  arg0       : Array UInt32
  arg1       : Array UInt32
  hash32     : Array UInt32
  bvarMaskLo : Array UInt32
  bvarMaskHi : Array UInt32
  deriving Inhabited

namespace EnvExprPage

def empty (cap : Nat := 256) : EnvExprPage :=
  { info       := envEmptyU32 cap
    arg0       := envEmptyU32 cap
    arg1       := envEmptyU32 cap
    hash32     := envEmptyU32 cap
    bvarMaskLo := envEmptyU32 cap
    bvarMaskHi := envEmptyU32 cap }

@[inline] def pushNode (pg : EnvExprPage) (info a0 a1 h mLo mHi : UInt32) : EnvExprPage :=
  let ⟨inf, x0, x1, hs, lo, hi⟩ := pg
  ⟨inf.push (info ||| (0 : UInt32)),
   x0.push (a0 ||| (0 : UInt32)),
   x1.push (a1 ||| (0 : UInt32)),
   hs.push (nonZeroHash32 h),
   lo.push (mLo ||| (0 : UInt32)),
   hi.push (mHi ||| (0 : UInt32))⟩

end EnvExprPage

/-- Paged `24 B/node` immutable `PhaseA` expression arena (`bit 29 = 0`).
Slot `0` is `nullHandle`, slot `1` is `blankHandle` (closed `isProofFastBit = 1`),
and real `PhaseA` nodes occupy `2 .. totalSize - 1`. -/
structure EnvExprSoA where
  pages     : Array EnvExprPage
  emptyPg   : EnvExprPage
  totalSize : UInt32
  lvlSlices : Array UInt32
  extra0    : Array UInt32
  extra1    : Array UInt32
  natPool   : Array Nat
  strOff    : Array UInt32
  strBytes  : Array UInt8
  hc        : ShardedEnvMap64
  deriving Inhabited

namespace EnvExprSoA

def empty (cap : Nat := 256) : EnvExprSoA :=
  let pg0 := EnvExprPage.empty cap
  -- Slot 0: nullHandle; Slot 1: blankHandle (closed isProofFast witness)
  let pg1 := pg0.pushNode (0 : UInt32) (0 : UInt32) (0 : UInt32) (1 : UInt32) (0 : UInt32) (0 : UInt32)
  let blankInfo := packInfo etagSort false false false true pwCodeAlways (0 : UInt32)
  let pg2 := pg1.pushNode blankInfo (0 : UInt32) (0 : UInt32) (0x5B1A4C01 : UInt32) (0 : UInt32) (0 : UInt32)
  { pages     := (Array.emptyWithCapacity 35).push pg2
    emptyPg   := EnvExprPage.empty 0
    totalSize := firstNodeHandle
    lvlSlices := envEmptyU32 64
    extra0    := envEmptyU32 32
    extra1    := envEmptyU32 32
    natPool   := envEmptyNat 16 cap
    strOff    := envEmptyU32 16
    strBytes  := envEmptyU8 64
    hc        := ShardedEnvMap64.empty 64 }

@[inline] def size (a : EnvExprSoA) : Nat := a.totalSize.toNat
@[inline] def pageOf (a : EnvExprSoA) (e : ExprId) : EnvExprPage :=
  a.pages.getD (e >>> exprPageShift).toNat a.emptyPg
@[inline] def offOf (e : ExprId) : Nat := (e &&& exprPageMask).toNat

/-- Out-of-line paged SoA reader kept non-inlined via a 0-step recursive barrier so
`IxCC`'s ANF inliner does not duplicate paged `EnvExprPage` lookups across 489 call sites. -/
def readPageFieldBody (a : EnvExprSoA) (e : ExprId) (fld : UInt32) : UInt32 :=
  let pg := a.pageOf e
  let off := offOf e
  if fld == (0 : UInt32) then (pg.info.getD off (0 : UInt32)) ||| (0 : UInt32)
  else if fld == (1 : UInt32) then (pg.arg0.getD off (0 : UInt32)) ||| (0 : UInt32)
  else if fld == (2 : UInt32) then (pg.arg1.getD off (0 : UInt32)) ||| (0 : UInt32)
  else if fld == (3 : UInt32) then (pg.hash32.getD off (1 : UInt32)) ||| (0 : UInt32)
  else if fld == (4 : UInt32) then (pg.bvarMaskLo.getD off (0 : UInt32)) ||| (0 : UInt32)
  else (pg.bvarMaskHi.getD off (0 : UInt32)) ||| (0 : UInt32)

def readPageField (a : EnvExprSoA) (e : ExprId) (fld : UInt32) : Nat → UInt32
  | 0 => a.readPageFieldBody e fld
  | n + 1 => a.readPageField e fld n

@[inline] def infoAt (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (0 : UInt32) 0
@[inline] def arg0At (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (1 : UInt32) 0
@[inline] def arg1At (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (2 : UInt32) 0
@[inline] def hashAt (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (3 : UInt32) 0
@[inline] def maskLoAt (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (4 : UInt32) 0
@[inline] def maskHiAt (a : EnvExprSoA) (e : ExprId) : UInt32 := a.readPageField e (5 : UInt32) 0

def pushNode (ea : EnvExprSoA) (info a0 a1 h mLo mHi : UInt32) : EnvExprSoA × ExprId :=
  let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea
  if !Nat.blt (totalSize.toNat + 1) maxPhaseAHandles then
    (⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩,
     fallbackSentinel32)
  else
    let id := totalSize
    let lastIdx := pages.size - 1
    let pg := pages.getD lastIdx emptyPg
    if Nat.blt 0 pages.size && Nat.blt pg.info.size exprPageSize then
      let cleared := pages.setIfInBounds lastIdx emptyPg
      let pg' := pg.pushNode info a0 a1 h mLo mHi
      (⟨cleared.setIfInBounds lastIdx pg', emptyPg, totalSize + (1 : UInt32),
        lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, id)
    else
      let pgNew := (EnvExprPage.empty 1024).pushNode info a0 a1 h mLo mHi
      (⟨pages.push pgNew, emptyPg, totalSize + (1 : UInt32),
        lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, id)

end EnvExprSoA

/-! ## `ConstSoA` (`40 B/const` = 10 × `Array UInt32`) + `RecRuleSoA` + `ProjTableSoA` -/

def ckindEmpty  : UInt32 := 0
def ckindAxiom  : UInt32 := 1
def ckindDefn   : UInt32 := 2
def ckindThm    : UInt32 := 3
def ckindOpaque : UInt32 := 4
def ckindInd    : UInt32 := 5
def ckindCtor   : UInt32 := 6
def ckindRec    : UInt32 := 7

def hintOpaque  : UInt32 := 0
def hintAbbrev  : UInt32 := 1
def hintRegular : UInt32 := 2

def pflagNeverProp      : UInt32 := 1
def pflagTypeNeverZero  : UInt32 := 2
def pflagAlwaysProp     : UInt32 := 4
def pflagTypeAlwaysZero : UInt32 := 8

/-- Pack `ConstSoA.meta0`:
`kind[3b] | hintKind[2b] | canUnfold[1b] | propFlags[4b] | numLvls[6b] | typeArity[16b]`. -/
@[inline] def packConstMeta0 (kind hintKind : UInt32) (canUnfold : Bool)
    (propFlags numLvls typeArity : UInt32) : UInt32 :=
  (kind &&& (0x07 : UInt32)) |||
  ((hintKind &&& (0x03 : UInt32)) <<< (3 : UInt32)) |||
  (if canUnfold then ((1 : UInt32) <<< (5 : UInt32)) else (0 : UInt32)) |||
  ((propFlags &&& (0x0F : UInt32)) <<< (6 : UInt32)) |||
  ((numLvls &&& (0x3F : UInt32)) <<< (10 : UInt32)) |||
  ((typeArity &&& (0xFFFF : UInt32)) <<< (16 : UInt32))

@[inline] def cmetaKind (m : UInt32) : UInt32 := m &&& (0x07 : UInt32)
@[inline] def cmetaHintKind (m : UInt32) : UInt32 := (m >>> (3 : UInt32)) &&& (0x03 : UInt32)
@[inline] def cmetaCanUnfold (m : UInt32) : Bool := ((m >>> (5 : UInt32)) &&& (1 : UInt32)) != (0 : UInt32)
@[inline] def cmetaPropFlags (m : UInt32) : UInt32 := (m >>> (6 : UInt32)) &&& (0x0F : UInt32)
@[inline] def cmetaNumLvls (m : UInt32) : UInt32 := (m >>> (10 : UInt32)) &&& (0x3F : UInt32)
@[inline] def cmetaTypeArity (m : UInt32) : UInt32 := m >>> (16 : UInt32)

/-- Pack `aux0` for `rec`/`ctor`: `(hi16 << 16) | lo16`. -/
@[inline] def packHiLo16 (hi lo : UInt32) : UInt32 :=
  ((hi &&& (0xFFFF : UInt32)) <<< (16 : UInt32)) ||| (lo &&& (0xFFFF : UInt32))

@[inline] def hi16 (w : UInt32) : UInt32 := w >>> (16 : UInt32)
@[inline] def lo16 (w : UInt32) : UInt32 := w &&& (0xFFFF : UInt32)

/-- Pack `RecRuleSoA` slice into `aux1` for `ckindRec`: `(count[8b] << 24) | start[24b]`. -/
@[inline] def packRecRulesSlice (start count : UInt32) : UInt32 :=
  ((count &&& (0xFF : UInt32)) <<< (24 : UInt32)) ||| (start &&& (0x00FFFFFF : UInt32))

@[inline] def recRulesStart (w : UInt32) : Nat := (w &&& (0x00FFFFFF : UInt32)).toNat
@[inline] def recRulesCount (w : UInt32) : Nat := (w >>> (24 : UInt32)).toNat

/-- Recursor rule flags (`RecRuleSoA.flags`). -/
def rflagPlain       : UInt32 := 1
def rflagIsK         : UInt32 := 2
def rflagIsEta       : UInt32 := 4
def rflagParamsBlind : UInt32 := 8
def rflagInert       : UInt32 := 16

/-- Inductive capability bits stored in `ConstSoA.aux0` for `ckindInd`. -/
def indCapEta      : UInt32 := 1
def indCapUnitLike : UInt32 := 2
def indCapRuleK    : UInt32 := 4

/-- `40 B/const` flat SoA constant table (`10 × Array UInt32`, exact §2.1 layout).
Enforces `canUnfold = 0 ∧ valOrOff = 0` for all `thm`/`opaque`/`axiom` entries. -/
structure ConstSoA where
  meta0     : Array UInt32
  typeId    : Array UInt32
  valOrOff  : Array UInt32
  aux0      : Array UInt32
  aux1      : Array UInt32
  declLimit : Array UInt32
  npMaskLo  : Array UInt32
  npMaskHi  : Array UInt32
  maxDepKey : Array UInt32
  capsSnap  : Array UInt32
  deriving Inhabited

namespace ConstSoA

def empty (cap : Nat := 128) : ConstSoA :=
  let c := if Nat.blt cap cidFirstUser.toNat then cidFirstUser.toNat else cap
  { meta0     := mkEnvFill32 c (0 : UInt32)
    typeId    := mkEnvFill32 c nullHandle
    valOrOff  := mkEnvFill32 c nullHandle
    aux0      := mkEnvFill32 c (0 : UInt32)
    aux1      := mkEnvFill32 c (0 : UInt32)
    declLimit := mkEnvFill32 c notFound32
    npMaskLo  := mkEnvFill32 c (0xFFFFFFFF : UInt32)
    npMaskHi  := mkEnvFill32 c (0xFFFFFFFF : UInt32)
    maxDepKey := mkEnvFill32 c (0 : UInt32)
    capsSnap  := mkEnvFill32 c (0 : UInt32) }

@[inline] def size (cs : ConstSoA) : Nat := cs.meta0.size

def growToLoop : Nat → ConstSoA → ConstSoA
  | 0, cs => cs
  | n + 1, cs =>
    let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs
    growToLoop n
      ⟨m0.push 0, ty.push nullHandle, val.push nullHandle,
       a0.push 0, a1.push 0, dl.push notFound32,
       nLo.push (0xFFFFFFFF : UInt32), nHi.push (0xFFFFFFFF : UInt32),
       md.push 0, cp.push 0⟩

def ensureCap (cs : ConstSoA) (idx : Nat) : ConstSoA :=
  if Nat.blt idx cs.meta0.size then cs
  else growToLoop (idx + 1 - cs.meta0.size) cs

/-- Write one constant entry at `cid` (enforcing `valOrOff = 0` whenever `!canUnfold` or `kind != ckindDefn`). -/
def setEntry (cs : ConstSoA) (cid : ConstId)
    (meta0 typeId valOrOff aux0 aux1 declLimit npMaskLo npMaskHi maxDepKey capsSnap : UInt32) : ConstSoA :=
  let idx := cid.toNat
  let cs1 := cs.ensureCap idx
  let kind := cmetaKind meta0
  -- Structural fence against Gratzer / thm-opaque body leaks: ONLY ckindDefn with canUnfold=1 stores a value!
  let allowVal := kind == ckindDefn && cmetaCanUnfold meta0
  let safeVal := if allowVal then valOrOff else nullHandle
  let safeMeta :=
    if allowVal then meta0
    else meta0 &&& (0xFFFFFFDF : UInt32)  -- clear canUnfold bit 5
  let safeNpHi := npMaskHi ||| (0x80000000 : UInt32)  -- sticky bit 63 always 1
  let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs1
  { meta0     := m0.setIfInBounds idx (safeMeta ||| (0 : UInt32))
    typeId    := ty.setIfInBounds idx (typeId ||| (0 : UInt32))
    valOrOff  := val.setIfInBounds idx (safeVal ||| (0 : UInt32))
    aux0      := a0.setIfInBounds idx (aux0 ||| (0 : UInt32))
    aux1      := a1.setIfInBounds idx (aux1 ||| (0 : UInt32))
    declLimit := dl.setIfInBounds idx (declLimit ||| (0 : UInt32))
    npMaskLo  := nLo.setIfInBounds idx (npMaskLo ||| (0 : UInt32))
    npMaskHi  := nHi.setIfInBounds idx (safeNpHi ||| (0 : UInt32))
    maxDepKey := md.setIfInBounds idx (maxDepKey ||| (0 : UInt32))
    capsSnap  := cp.setIfInBounds idx (capsSnap ||| (0 : UInt32)) }

@[inline] def meta0At (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.meta0.getD cid.toNat (0 : UInt32)) ||| (0 : UInt32)
@[inline] def typeIdAt (cs : ConstSoA) (cid : ConstId) : ExprId :=
  (cs.typeId.getD cid.toNat nullHandle) ||| (0 : UInt32)
@[inline] def valAt (cs : ConstSoA) (cid : ConstId) : ExprId :=
  (cs.valOrOff.getD cid.toNat nullHandle) ||| (0 : UInt32)
@[inline] def aux0At (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.aux0.getD cid.toNat (0 : UInt32)) ||| (0 : UInt32)
@[inline] def aux1At (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.aux1.getD cid.toNat (0 : UInt32)) ||| (0 : UInt32)
@[inline] def declLimitAt (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.declLimit.getD cid.toNat notFound32) ||| (0 : UInt32)
@[inline] def npMaskLoAt (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.npMaskLo.getD cid.toNat (0xFFFFFFFF : UInt32)) ||| (0 : UInt32)
@[inline] def npMaskHiAt (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.npMaskHi.getD cid.toNat (0xFFFFFFFF : UInt32)) ||| (0 : UInt32)
@[inline] def maxDepKeyAt (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.maxDepKey.getD cid.toNat (0 : UInt32)) ||| (0 : UInt32)
@[inline] def capsSnapAt (cs : ConstSoA) (cid : ConstId) : UInt32 :=
  (cs.capsSnap.getD cid.toNat (0 : UInt32)) ||| (0 : UInt32)

/-- Strict prefix visibility test: constant `cid` is visible at task limit `limit`
iff `cid` is present (`kind != ckindEmpty`) and `declLimit < limit`. -/
@[inline] def isVisibleAt (cs : ConstSoA) (cid limit : UInt32) : Bool :=
  Nat.blt cid.toNat cs.meta0.size &&
  cmetaKind (cs.meta0At cid) != ckindEmpty &&
  u32Lt (cs.declLimitAt cid) limit

end ConstSoA

/-- Flat `.packed .w32` SoA table of recursor iota rules (`PhaseA`). -/
structure RecRuleSoA where
  ctorCid    : Array UInt32
  ctorParams : Array UInt32
  nfields    : Array UInt32
  rhs        : Array UInt32
  flags      : Array UInt32
  deriving Inhabited

namespace RecRuleSoA

def empty (cap : Nat := 64) : RecRuleSoA :=
  { ctorCid    := envEmptyU32 cap
    ctorParams := envEmptyU32 cap
    nfields    := envEmptyU32 cap
    rhs        := envEmptyU32 cap
    flags      := envEmptyU32 cap }

@[inline] def size (r : RecRuleSoA) : Nat := r.ctorCid.size

def pushRule (r : RecRuleSoA) (ctorCid ctorParams nfields rhs flags : UInt32) : RecRuleSoA × UInt32 :=
  let ⟨cc, cp, nf, rh, fl⟩ := r
  let idx := UInt32.ofNat cc.size
  (⟨cc.push (ctorCid ||| (0 : UInt32)),
    cp.push (ctorParams ||| (0 : UInt32)),
    nf.push (nfields ||| (0 : UInt32)),
    rh.push (rhs ||| (0 : UInt32)),
    fl.push (flags ||| (0 : UInt32))⟩, idx)

end RecRuleSoA

/-- Flat `.packed .w32` SoA table of structure projection tables (`PhaseA`).
Index `0` is reserved as an empty sentinel (`projTableIdx == 0` means no table). -/
structure ProjTableSoA where
  structCid  : Array UInt32
  ctorCid    : Array UInt32
  numLvls    : Array UInt32
  numParams  : Array UInt32
  numFields  : Array UInt32
  structSort : Array UInt32
  bodyStart  : Array UInt32
  guardStart : Array UInt32
  bodies     : Array UInt32
  guards     : Array UInt32
  deriving Inhabited

namespace ProjTableSoA

def empty (cap : Nat := 32) : ProjTableSoA :=
  { structCid  := (envEmptyU32 cap).push (0 : UInt32)
    ctorCid    := (envEmptyU32 cap).push (0 : UInt32)
    numLvls    := (envEmptyU32 cap).push (0 : UInt32)
    numParams  := (envEmptyU32 cap).push (0 : UInt32)
    numFields  := (envEmptyU32 cap).push (0 : UInt32)
    structSort := (envEmptyU32 cap).push (0 : UInt32)
    bodyStart  := (envEmptyU32 cap).push (0 : UInt32)
    guardStart := (envEmptyU32 cap).push (0 : UInt32)
    bodies     := envEmptyU32 (cap * 4)
    guards     := envEmptyU32 (cap * 4) }

def appendU32Loop (src : Array UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble src.size i then acc
    else appendU32Loop src rem (i + 1) (acc.push ((src.getD i (0 : UInt32)) ||| (0 : UInt32)))

def pushTable (p : ProjTableSoA) (structCid ctorCid numLvls numParams structSort : UInt32)
    (fieldBodies : Array ExprId) (fieldGuards : Array LevelId) : ProjTableSoA × UInt32 :=
  let ⟨sc, cc, nl, np, nf, ss, bs, gs, bd, gd⟩ := p
  let idx := UInt32.ofNat sc.size
  let bStart := UInt32.ofNat bd.size
  let gStart := UInt32.ofNat gd.size
  let nF := UInt32.ofNat fieldBodies.size
  (⟨sc.push (structCid ||| (0 : UInt32)),
    cc.push (ctorCid ||| (0 : UInt32)),
    nl.push (numLvls ||| (0 : UInt32)),
    np.push (numParams ||| (0 : UInt32)),
    nf.push nF,
    ss.push (structSort ||| (0 : UInt32)),
    bs.push bStart,
    gs.push gStart,
    appendU32Loop fieldBodies fieldBodies.size 0 bd,
    appendU32Loop fieldGuards fieldGuards.size 0 gd⟩, idx)

end ProjTableSoA

/-! ## `TaskPermSoA` (`24 B/task` — namespace schedule & `.thm` lazy proof slices) -/

def taskFlagIsThm         : UInt32 := 1
def taskFlagIsDefn        : UInt32 := 2
def taskFlagIsOpaque      : UInt32 := 4
def taskFlagNeedsFallback : UInt32 := 8
def taskFlagCheckValEq    : UInt32 := 16

/-- `24 B/task` (`6 × Array UInt32`) Phase-B task schedule table.
`.thm` proof bodies stay unexpanded in `sharedInputBase` (`0x0200_0000_0000`) and
are referenced here by `(proofByteOff, proofByteLen)`. -/
structure TaskPermSoA where
  taskCid       : Array UInt32
  taskDeclLimit : Array UInt32
  taskCapsSnap  : Array UInt32
  taskFlags     : Array UInt32
  proofByteOff  : Array UInt32
  proofByteLen  : Array UInt32
  deriving Inhabited

namespace TaskPermSoA

def empty (cap : Nat := 64) : TaskPermSoA :=
  { taskCid       := envEmptyU32 cap
    taskDeclLimit := envEmptyU32 cap
    taskCapsSnap  := envEmptyU32 cap
    taskFlags     := envEmptyU32 cap
    proofByteOff  := envEmptyU32 cap
    proofByteLen  := envEmptyU32 cap }

@[inline] def size (t : TaskPermSoA) : Nat := t.taskCid.size

def pushTask (t : TaskPermSoA) (cid limit caps flags proofOff proofLen : UInt32) : TaskPermSoA :=
  let ⟨tc, tl, tcp, tf, po, pl⟩ := t
  ⟨tc.push (cid ||| (0 : UInt32)),
   tl.push (limit ||| (0 : UInt32)),
   tcp.push (caps ||| (0 : UInt32)),
   tf.push (flags ||| (0 : UInt32)),
   po.push (proofOff ||| (0 : UInt32)),
   pl.push (proofLen ||| (0 : UInt32))⟩

end TaskPermSoA

/-! ## Immutable `PhaseA` Global Environment (`ConIxEnv` + `ConIxEnvBox`) -/

/-- Complete `PhaseA` environment sealed with `mprotect(PROT_READ)` before `seccomp`
and Phase-B worker launch (`0x0180_0000_0000`). -/
structure ConIxEnv where
  levels    : EnvLevelSoA
  exprs     : EnvExprSoA
  consts    : ConstSoA
  recRules  : RecRuleSoA
  projTbls  : ProjTableSoA
  tasks     : TaskPermSoA
  constKeys : Array (Key .anon)
  failed    : Bool := false
  deriving Inhabited

/-- Zero 64-byte `Address` built via `mkFillU8` (avoiding `Array.replicate`/`List.replicate`
sharing with `IxMP` under `ixcc --nat-cells`). -/
def conIxZeroAddr : Address := ⟨ByteArray.mk (mkFillU8 64 0)⟩

/-- Unique internal sentinel key for unused/empty `ConstSoA` slots (`idx`), strictly disjoint
from `.role _`, `.id _`, and every non-reserved constant key so `FastEnvSim.keyInj` holds
across all slots `c₁ c₂ < ce.consts.size`. -/
def conIxEmptyKey (idx : Nat) : Key .anon :=
  .aux (.aux (.id conIxZeroAddr) .projTable) (.projFn idx)

namespace ConIxEnv

def mkDefaultKeysLoop : Nat → Array (Key .anon) → Array (Key .anon)
  | 0, acc => acc
  | n + 1, acc =>
    let idx := acc.size
    let k : Key .anon := match cidToRole? (UInt32.ofNat idx) with
      | some r => .role r
      | none => conIxEmptyKey idx
    mkDefaultKeysLoop n (acc.push k)

def empty (constCap : Nat := 128) (exprCap : Nat := 256) : ConIxEnv :=
  let c := if Nat.blt constCap cidFirstUser.toNat then cidFirstUser.toNat else constCap
  { levels    := EnvLevelSoA.empty 64
    exprs     := EnvExprSoA.empty exprCap
    consts    := ConstSoA.empty c
    recRules  := RecRuleSoA.empty 64
    projTbls  := ProjTableSoA.empty 32
    tasks     := TaskPermSoA.empty 64
    constKeys := mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))
    failed    := false }

/-- Record a `Key .anon` for `cid` (used by `toExpr`/`toHExpr` and Track 2/3 interop). -/
def setConstKey (env : ConIxEnv) (cid : ConstId) (k : Key .anon) : ConIxEnv :=
  let idx := cid.toNat
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, ks0, failed⟩ := env
  let ks :=
    if Nat.blt idx ks0.size then ks0.setIfInBounds idx k
    else
      let rec pad : Nat → Array (Key .anon) → Array (Key .anon)
        | 0, arr => arr
        | m + 1, arr => pad m (arr.push (conIxEmptyKey arr.size))
      (pad (idx + 1 - ks0.size) ks0).setIfInBounds idx k
  ⟨levels, exprs, consts, recRules, projTbls, tasks, ks, failed⟩

/-- Read the `Key .anon` for `cid` (falls back to pinned role or `conIxEmptyKey cid.toNat`). -/
def keyOfCid (env : ConIxEnv) (cid : ConstId) : Key .anon :=
  if Nat.blt cid.toNat env.constKeys.size then
    env.constKeys.getD cid.toNat (conIxEmptyKey cid.toNat)
  else match cidToRole? cid with
    | some r => .role r
    | none => conIxEmptyKey cid.toNat

/-- Push an `extra0`/`extra1` pair into `EnvExprSoA`. -/
def pushEnvExtra (env : ConIxEnv) (v0 v1 : UInt32) : ConIxEnv × UInt32 :=
  let ⟨levels, ea, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea
  let idx := extra0.size
  if !Nat.blt idx maxPhaseAHandles then
    let ea0 : EnvExprSoA := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
    (⟨levels, ea0, consts, recRules, projTbls, tasks, constKeys, failed⟩, fallbackSentinel32)
  else
    let ea' : EnvExprSoA :=
      ⟨pages, emptyPg, totalSize, lvlSlices,
       extra0.push (v0 ||| (0 : UInt32)),
       extra1.push (v1 ||| (0 : UInt32)),
       natPool, strOff, strBytes, hc⟩
    (⟨levels, ea', consts, recRules, projTbls, tasks, constKeys, failed⟩, UInt32.ofNat idx)

/-- Push a level slice into `EnvExprSoA.lvlSlices`. -/
def pushEnvLvlSlice (env : ConIxEnv) (us : Array LevelId) : ConIxEnv × UInt32 :=
  let ⟨levels, ea, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea
  let start := lvlSlices.size
  let sl := packLvlSlice start us.size
  if !Nat.blt start 0x02000000 || isSentinel32 sl then
    let ea0 : EnvExprSoA := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
    (⟨levels, ea0, consts, recRules, projTbls, tasks, constKeys, failed⟩, fallbackSentinel32)
  else
    let rec go : Nat → Nat → Array UInt32 → Array UInt32
      | 0, _, acc => acc
      | rem + 1, i, acc =>
        if Nat.ble us.size i then acc
        else go rem (i + 1) (acc.push ((us.getD i (0 : UInt32)) ||| (0 : UInt32)))
    let ea' : EnvExprSoA :=
      ⟨pages, emptyPg, totalSize, go us.size 0 lvlSlices,
       extra0, extra1, natPool, strOff, strBytes, hc⟩
    (⟨levels, ea', consts, recRules, projTbls, tasks, constKeys, failed⟩, sl)

/-- Intern an exact 2-operand expression node into `PhaseA` `EnvExprSoA` (strict line-1 destructure → RC=1!). -/
def internEnvExpr2 (env : ConIxEnv) (etag a0 a1 info h mLo mHi : UInt32) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let exact := ((a0 ||| a1) &&& (0xC0000000 : UInt32)) == (0 : UInt32) && u32Lt etag (14 : UInt32)
  let h := nonZeroHash32 h
  if exact && infoPwCode info == pwCodeUnknown then
    let key := packTagPair29 etag.toUInt8 (a0 &&& scratchIdxMask32) (a1 &&& scratchIdxMask32)
    let hit := exprs.hc.getRaw key
    if hit != notFound32 && u32Lt hit exprs.totalSize &&
        exprs.infoAt hit == info &&
        exprs.arg0At hit == a0 &&
        exprs.arg1At hit == a1 then
      (⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩, hit)
    else
      let (ea1, id) := exprs.pushNode info a0 a1 h mLo mHi
      if isSentinel32 id then
        (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)
      else
        let ea2 :=
          if hit == notFound32 then
            let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea1
            ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc.insert key id⟩
          else ea1
        (⟨levels, ea2, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)
  else
    let (ea1, id) := exprs.pushNode info a0 a1 h mLo mHi
    (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

/-- Phase-A smart constructors computing `info`, `hash32`, and `(bvarMaskLo, bvarMaskHi)`. -/
def mkBVar (env : ConIxEnv) (idx : UInt32) : ConIxEnv × ExprId :=
  let (mLo, mHi) := singleBVarMask32 idx.toNat
  let info := packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)
  let h := mixHash32 (3 : UInt32) idx
  env.internEnvExpr2 etagBVar idx (0 : UInt32) info h mLo mHi

def mkSort (env : ConIxEnv) (u : LevelId) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let hasLP := levels.hasParamAt u.toNat
  let info := packInfo etagSort false hasLP false false pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (7 : UInt32) u
  (ConIxEnv.mk levels exprs consts recRules projTbls tasks constKeys failed).internEnvExpr2
    etagSort u (0 : UInt32) info h (0 : UInt32) (0 : UInt32)

def mkConst0 (env : ConIxEnv) (cid : ConstId) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let m0 := consts.meta0At cid
  let pf := cmetaPropFlags m0
  let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (0 : UInt32)
  let info := packInfo etagConst0 false false false isPrf pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (11 : UInt32) cid
  (ConIxEnv.mk levels exprs consts recRules projTbls tasks constKeys failed).internEnvExpr2
    etagConst0 cid (0 : UInt32) info h (0 : UInt32) (0 : UInt32)

def mkConst1 (env : ConIxEnv) (cid : ConstId) (u : LevelId) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let m0 := consts.meta0At cid
  let pf := cmetaPropFlags m0
  let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (1 : UInt32)
  let hasLP := levels.hasParamAt u.toNat
  let info := packInfo etagConst1 false hasLP false isPrf pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (13 : UInt32) (mixHash32 cid u)
  (ConIxEnv.mk levels exprs consts recRules projTbls tasks constKeys failed).internEnvExpr2
    etagConst1 cid u info h (0 : UInt32) (0 : UInt32)

def mkConst (env : ConIxEnv) (cid : ConstId) (us : Array LevelId) : ConIxEnv × ExprId :=
  if Nat.beq us.size 0 then env.mkConst0 cid
  else if Nat.beq us.size 1 then env.mkConst1 cid (us.getD 0 (0 : UInt32))
  else
    let (env1, sl) := env.pushEnvLvlSlice us
    if isSentinel32 sl then (env1, sl)
    else
      let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
      let rec anyLP : Nat → Nat → Bool
        | 0, _ => false
        | rem + 1, i =>
          if Nat.ble us.size i then false
          else if levels.hasParamAt (us.getD i (0 : UInt32)).toNat then true
          else anyLP rem (i + 1)
      let rec hashUs : Nat → Nat → UInt32 → UInt32
        | 0, _, acc => acc
        | rem + 1, i, acc =>
          if Nat.ble us.size i then acc
          else hashUs rem (i + 1) (mixHash32 acc (us.getD i (0 : UInt32)))
      let m0 := consts.meta0At cid
      let pf := cmetaPropFlags m0
      let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) &&
        Nat.beq us.size (cmetaNumLvls m0).toNat
      let hasLP := anyLP us.size 0
      let info := packInfo etagConst false hasLP false isPrf pwCodeUnknown (0 : UInt32)
      let h := hashUs us.size 0 (mixHash32 (17 : UInt32) cid)
      let (ea1, id) := exprs.pushNode info cid sl h (0 : UInt32) (0 : UInt32)
      (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def mkApp (env : ConIxEnv) (fn arg : ExprId) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let fi := exprs.infoAt fn
  let ai := exprs.infoAt arg
  let hasFV := infoHasFVar fi || infoHasFVar ai
  let hasLP := infoHasLP fi || infoHasLP ai
  let hasLPj := infoHasLetProj fi || infoHasLetProj ai
  -- Prop-ness is invariant under application (`headProofPW` property)
  let isPrf := infoIsProofFast fi
  let bvb := u32Max (infoBVarBound fi) (infoBVarBound ai)
  let mLo := exprs.maskLoAt fn ||| exprs.maskLoAt arg
  let mHi := exprs.maskHiAt fn ||| exprs.maskHiAt arg
  let info := packInfo etagApp hasFV hasLP hasLPj isPrf pwCodeUnknown bvb
  let h := mixHash32 (19 : UInt32) (mixHash32 (exprs.hashAt fn) (exprs.hashAt arg))
  (ConIxEnv.mk levels exprs consts recRules projTbls tasks constKeys failed).internEnvExpr2
    etagApp fn arg info h mLo mHi

def mkLam (env : ConIxEnv) (domTy body : ExprId) (pwCode : UInt32 := pwCodeNever) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let di := exprs.infoAt domTy
  let bi := exprs.infoAt body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  -- Unapplied `λ` prop-ness is checked directly on `etagLam && pwCode == pwCodeAlways`
  -- so `mkApp` never propagates `isProofFast` through an applied `λ` (`PropRead.proofPW`).
  let isPrf := false
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let (sLo, sHi) := shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)
  let mLo := exprs.maskLoAt domTy ||| sLo
  let mHi := exprs.maskHiAt domTy ||| sHi
  let info := packInfo etagLam hasFV hasLP hasLPj isPrf pwCode bvb
  let h := mixHash32 (23 : UInt32) (mixHash32 (exprs.hashAt domTy) (mixHash32 (exprs.hashAt body) pwCode))
  let (ea1, id) := exprs.pushNode info domTy body h mLo mHi
  (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def mkForallE (env : ConIxEnv) (domTy body : ExprId) (pwCode : UInt32 := pwCodeNever) : ConIxEnv × ExprId :=
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let di := exprs.infoAt domTy
  let bi := exprs.infoAt body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let (sLo, sHi) := shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)
  let mLo := exprs.maskLoAt domTy ||| sLo
  let mHi := exprs.maskHiAt domTy ||| sHi
  let info := packInfo etagForallE hasFV hasLP hasLPj false pwCode bvb
  let h := mixHash32 (29 : UInt32) (mixHash32 (exprs.hashAt domTy) (mixHash32 (exprs.hashAt body) pwCode))
  let (ea1, id) := exprs.pushNode info domTy body h mLo mHi
  (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def mkLetE (env : ConIxEnv) (ty val body : ExprId) : ConIxEnv × ExprId :=
  let (env1, ex) := env.pushEnvExtra val body
  if isSentinel32 ex then (env1, ex)
  else
    let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
    let ti := exprs.infoAt ty
    let vi := exprs.infoAt val
    let bi := exprs.infoAt body
    let hasFV := infoHasFVar ti || infoHasFVar vi || infoHasFVar bi
    let hasLP := infoHasLP ti || infoHasLP vi || infoHasLP bi
    let bvb := u32Max (u32Max (infoBVarBound ti) (infoBVarBound vi)) (satPred16 (infoBVarBound bi))
    let (sLo, sHi) := shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)
    let mLo := exprs.maskLoAt ty ||| exprs.maskLoAt val ||| sLo
    let mHi := exprs.maskHiAt ty ||| exprs.maskHiAt val ||| sHi
    let info := packInfo etagLetE hasFV hasLP true false pwCodeUnknown bvb
    let h := mixHash32 (31 : UInt32)
      (mixHash32 (exprs.hashAt ty) (mixHash32 (exprs.hashAt val) (exprs.hashAt body)))
    let (ea1, id) := exprs.pushNode info ty ex h mLo mHi
    (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def mkNatLit (env : ConIxEnv) (n : Nat) : ConIxEnv × ExprId :=
  let ⟨levels, ea, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  if Nat.blt n 0x10000000000000000 then
    let lo := UInt32.ofNat n
    let hi := UInt32.ofNat (n >>> 32)
    let info := packInfo etagNatImm false false false false pwCodeUnknown (0 : UInt32)
    let h := mixHash32 (37 : UInt32) (mixHash32 lo hi)
    let (ea1, id) := ea.pushNode info lo hi h (0 : UInt32) (0 : UInt32)
    (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)
  else
    let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea
    let poolIdx := natPool.size
    if !Nat.blt poolIdx maxPhaseAHandles then
      (⟨levels, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩,
        consts, recRules, projTbls, tasks, constKeys, failed⟩, fallbackSentinel32)
    else
      let ea0 : EnvExprSoA :=
        ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool.push n, strOff, strBytes, hc⟩
      let info := packInfo etagNatBig false false false false pwCodeUnknown (0 : UInt32)
      let h := mixHash32 (41 : UInt32) (UInt32.ofNat n)
      let (ea1, id) := ea0.pushNode info (UInt32.ofNat poolIdx) (0 : UInt32) h (0 : UInt32) (0 : UInt32)
      (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def mkProj (env : ConIxEnv) (structCid fieldIdx : UInt32) (sub : ExprId) : ConIxEnv × ExprId :=
  let (env1, ex) := env.pushEnvExtra fieldIdx sub
  if isSentinel32 ex then (env1, ex)
  else
    let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
    let si := exprs.infoAt sub
    let info := packInfo etagProj (infoHasFVar si) (infoHasLP si) true false pwCodeUnknown (infoBVarBound si)
    let h := mixHash32 (43 : UInt32) (mixHash32 structCid (mixHash32 fieldIdx (exprs.hashAt sub)))
    let mLo := exprs.maskLoAt sub
    let mHi := exprs.maskHiAt sub
    let (ea1, id) := exprs.pushNode info structCid ex h mLo mHi
    (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

def appendBytesU8Loop (src : Array UInt8) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble src.size i then acc
    else appendBytesU8Loop src rem (i + 1) (acc.push ((src.getD i (0 : UInt8)) ||| (0 : UInt8)))

def hashBytesU8Loop (src : Array UInt8) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble src.size i then acc
    else hashBytesU8Loop src rem (i + 1) (mixHash32 acc (src.getD i (0 : UInt8)).toUInt32)

/-- Intern raw UTF-8 bytes as an `etagStrLit` in `PhaseA` `EnvExprSoA` (zero `String`). -/
def mkStrLit (env : ConIxEnv) (bs : Array UInt8) : ConIxEnv × ExprId :=
  let ⟨levels, ea, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
  let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := ea
  let offIdx := strOff.size
  let byteOff := strBytes.size
  if !Nat.blt offIdx maxPhaseAHandles || !Nat.blt byteOff maxPhaseAHandles || !Nat.blt bs.size 0x100000000 then
    (⟨levels, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩,
      consts, recRules, projTbls, tasks, constKeys, failed⟩, fallbackSentinel32)
  else
    let ea0 : EnvExprSoA :=
      ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool,
       strOff.push (UInt32.ofNat byteOff),
       appendBytesU8Loop bs bs.size 0 strBytes, hc⟩
    let info := packInfo etagStrLit false false false false pwCodeUnknown (0 : UInt32)
    let h := hashBytesU8Loop bs bs.size 0 (mixHash32 (47 : UInt32) (UInt32.ofNat bs.size))
    let (ea1, id) := ea0.pushNode info (UInt32.ofNat offIdx) (UInt32.ofNat bs.size) h (0 : UInt32) (0 : UInt32)
    (⟨levels, ea1, consts, recRules, projTbls, tasks, constKeys, failed⟩, id)

end ConIxEnv

/-- Two-constructor static `DataDecl` box around immutable `ConIxEnv` so `IxCC`
`ShapeInfer` keeps `ConIxArena`'s `DynData` layout 100% invariant across exported
and locally constructed environments without demoting worker-local `.packed .w32` arrays. -/
inductive ConIxEnvBox where
  | mk (env : ConIxEnv)
  | alt (env : ConIxEnv)
  deriving Inhabited

def ConIxEnvBox.wrap (env : ConIxEnv) : ConIxEnvBox :=
  if env.consts.size == 0x7FFFFFFF then .alt env else .mk env

@[inline] def ConIxEnvBox.get : ConIxEnvBox → ConIxEnv
  | .mk e => e
  | .alt e => e

/-! ## Tier 2: Fixed-Capacity `ScratchExprSoA` (`bit 29 = 1`, `O(1)` Bump Reset) -/

/-- Pre-allocated per-worker `PhaseB` scratch expression bump arena (`24 B/node`).
Handles have bit 29 = `1` (`0x2000_0002 .. 0x2000_0000 | (cap - 1)`).
`resetBump` resets all 6 bump cursors in `O(1)` time (zero `free`, zero `memset`). -/
structure ScratchExprSoA where
  info          : Array UInt32
  arg0          : Array UInt32
  arg1          : Array UInt32
  hash32        : Array UInt32
  bvarMaskLo    : Array UInt32
  bvarMaskHi    : Array UInt32
  lvlSlices     : Array UInt32
  extra0        : Array UInt32
  extra1        : Array UInt32
  natPool       : Array Nat
  strOff        : Array UInt32
  strBytes      : Array UInt8
  exprCount     : UInt32
  exprCap       : UInt32
  resetThresh   : UInt32
  lvlSliceCount : UInt32
  lvlSliceCap   : UInt32
  extraCount    : UInt32
  extraCap      : UInt32
  natCount      : UInt32
  natCap        : UInt32
  strOffCount   : UInt32
  strOffCap     : UInt32
  strByteCount  : UInt32
  strByteCap    : UInt32
  hc            : EpochMap64
  substMemo     : EpochMap64
  substEpoch    : UInt32
  deriving Inhabited

namespace ScratchExprSoA

/-- Allocate a worker-local `ScratchExprSoA` (`exprCap` default `524,288` = `12 MiB`,
or smaller for compact `32T` / self-tests). -/
def empty (exprCap : Nat := 16384) : ScratchExprSoA :=
  let ec := if Nat.blt exprCap 64 then 64 else exprCap
  let sc := natMax 64 (ec / 4)
  let xc := natMax 64 (ec / 4)
  let nc := natMax 32 (ec / 16)
  let bc := natMax 256 (ec / 2)
  let ec32 := UInt32.ofNat ec
  { info          := mkFill32 ec (0 : UInt32)
    arg0          := mkFill32 ec (0 : UInt32)
    arg1          := mkFill32 ec (0 : UInt32)
    hash32        := mkFill32 ec (1 : UInt32)
    bvarMaskLo    := mkFill32 ec (0 : UInt32)
    bvarMaskHi    := mkFill32 ec (0 : UInt32)
    lvlSlices     := mkFill32 sc (0 : UInt32)
    extra0        := mkFill32 xc (0 : UInt32)
    extra1        := mkFill32 xc (0 : UInt32)
    natPool       := mkFillNat nc 0
    strOff        := mkFill32 nc (0 : UInt32)
    strBytes      := mkFillU8 bc (0 : UInt8)
    exprCount     := firstNodeHandle
    exprCap       := ec32
    resetThresh   := (ec32 * (3 : UInt32)) >>> (2 : UInt32)
    lvlSliceCount := (0 : UInt32)
    lvlSliceCap   := UInt32.ofNat sc
    extraCount    := (0 : UInt32)
    extraCap      := UInt32.ofNat xc
    natCount      := (0 : UInt32)
    natCap        := UInt32.ofNat nc
    strOffCount   := (0 : UInt32)
    strOffCap     := UInt32.ofNat nc
    strByteCount  := (0 : UInt32)
    strByteCap    := UInt32.ofNat bc
    hc            := EpochMap64.empty (roundUpPow2 (ec / 2) 128 131072) 4
    substMemo     := EpochMap64.empty (roundUpPow2 (ec / 8) 256 32768) 4
    substEpoch    := (1 : UInt32) }

/-- `O(1)` bump reset (6 scalar stores, zero `free`, zero `memset`). -/
@[inline] def resetBump (s : ScratchExprSoA) : ScratchExprSoA :=
  { s with
    exprCount     := firstNodeHandle
    lvlSliceCount := (0 : UInt32)
    extraCount    := (0 : UInt32)
    natCount      := (0 : UInt32)
    strOffCount   := (0 : UInt32)
    strByteCount  := (0 : UInt32) }

@[inline] def clearStamps (s : ScratchExprSoA) : ScratchExprSoA :=
  let inf := s.info; let x0 := s.arg0; let x1 := s.arg1; let hs := s.hash32
  let lo := s.bvarMaskLo; let hi := s.bvarMaskHi; let sl := s.lvlSlices
  let e0 := s.extra0; let e1 := s.extra1; let np := s.natPool
  let so := s.strOff; let sb := s.strBytes
  let ec := s.exprCount; let ecap := s.exprCap; let rth := s.resetThresh
  let slc := s.lvlSliceCount; let slcap := s.lvlSliceCap
  let exc := s.extraCount; let excap := s.extraCap
  let nc := s.natCount; let ncap := s.natCap
  let soc := s.strOffCount; let socap := s.strOffCap
  let sbc := s.strByteCount; let sbcap := s.strByteCap
  let hc := s.hc; let sm := s.substMemo
  ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
   ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap,
   hc.clearStamps, sm.clearStamps, (1 : UInt32)⟩

/-- Advance the per-pass DAG memoization epoch (`O(1)` scalar bump, zero heap allocation). -/
def beginSubstMemo (s : ScratchExprSoA) : ScratchExprSoA :=
  let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
       ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
  let (nextEp, wrapped) := nextEpoch se
  let sm' := if wrapped then sm.clearStamps else sm
  ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
   ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm', nextEp⟩

@[inline] def substMemoGet (s : ScratchExprSoA) (key : UInt64) : ExprId :=
  s.substMemo.getSessionRaw key s.substEpoch

def substMemoPut (s : ScratchExprSoA) (key : UInt64) (val : ExprId) : ScratchExprSoA :=
  let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
       ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
  let sm' := sm.insertSession key val se
  ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
   ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm', se⟩

/-- Linear (`rc = 0`) hash-cons insert into `s.hc` (projects all fields before mutating `hc`). -/
@[inline] abbrev insertHc (s : ScratchExprSoA) (key : UInt64) (val epoch : UInt32) : ScratchExprSoA :=
  let inf := s.info; let x0 := s.arg0; let x1 := s.arg1; let hs := s.hash32
  let lo := s.bvarMaskLo; let hi := s.bvarMaskHi; let sl := s.lvlSlices
  let e0 := s.extra0; let e1 := s.extra1; let np := s.natPool
  let so := s.strOff; let sb := s.strBytes
  let ec := s.exprCount; let ecap := s.exprCap; let rth := s.resetThresh
  let slc := s.lvlSliceCount; let slcap := s.lvlSliceCap
  let exc := s.extraCount; let excap := s.extraCap
  let nc := s.natCount; let ncap := s.natCap
  let soc := s.strOffCount; let socap := s.strOffCap
  let sbc := s.strByteCount; let sbcap := s.strByteCap
  let hc := s.hc; let sm := s.substMemo; let se := s.substEpoch
  ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
   ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap,
   hc.insertSession key val epoch, sm, se⟩

@[inline] def needsReset (s : ScratchExprSoA) : Bool :=
  u32Le s.resetThresh s.exprCount ||
  u32Le ((s.extraCap * (3 : UInt32)) >>> (2 : UInt32)) s.extraCount ||
  u32Le ((s.lvlSliceCap * (3 : UInt32)) >>> (2 : UInt32)) s.lvlSliceCount ||
  u32Le ((s.natCap * (3 : UInt32)) >>> (2 : UInt32)) s.natCount

@[inline] def infoAt (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.info.getD locIdx (0 : UInt32)) ||| (0 : UInt32)
@[inline] def arg0At (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.arg0.getD locIdx (0 : UInt32)) ||| (0 : UInt32)
@[inline] def arg1At (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.arg1.getD locIdx (0 : UInt32)) ||| (0 : UInt32)
@[inline] def hashAt (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.hash32.getD locIdx (1 : UInt32)) ||| (0 : UInt32)
@[inline] def maskLoAt (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.bvarMaskLo.getD locIdx (0 : UInt32)) ||| (0 : UInt32)
@[inline] def maskHiAt (s : ScratchExprSoA) (locIdx : Nat) : UInt32 :=
  (s.bvarMaskHi.getD locIdx (0 : UInt32)) ||| (0 : UInt32)

/-- Allocate a scratch node in-place via `setIfInBounds` (returns `fallbackSentinel32` on cap hit). -/
def allocNode (s : ScratchExprSoA) (info a0 a1 _h mLo mHi : UInt32) : ScratchExprSoA × ExprId :=
  if u32Le s.exprCap s.exprCount then (s, fallbackSentinel32)
  else
    let idx := s.exprCount.toNat
    let id := mkScratchHandle idx
    let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
         ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
    (⟨inf.setIfInBounds idx (info ||| (0 : UInt32)),
      x0.setIfInBounds idx (a0 ||| (0 : UInt32)),
      x1.setIfInBounds idx (a1 ||| (0 : UInt32)),
      hs,
      lo.setIfInBounds idx (mLo ||| (0 : UInt32)),
      hi.setIfInBounds idx (mHi ||| (0 : UInt32)),
      sl, e0, e1, np, so, sb,
      ec + (1 : UInt32), ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩, id)

/-- Allocate an `(extra0, extra1)` pair in-place, returning a `bit 29 = 1` handle. -/
def allocExtra (s : ScratchExprSoA) (v0 v1 : UInt32) : ScratchExprSoA × UInt32 :=
  if u32Le s.extraCap s.extraCount then (s, fallbackSentinel32)
  else
    let idx := s.extraCount.toNat
    let h := mkScratchHandle idx
    let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
         ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
    (⟨inf, x0, x1, hs, lo, hi, sl,
      e0.setIfInBounds idx (v0 ||| (0 : UInt32)),
      e1.setIfInBounds idx (v1 ||| (0 : UInt32)),
      np, so, sb,
      ec, ecap, rth, slc, slcap, exc + (1 : UInt32), excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩, h)

/-- Allocate a `Nat` slot in-place, returning a `bit 29 = 1` handle. -/
def allocNat (s : ScratchExprSoA) (n : Nat) : ScratchExprSoA × UInt32 :=
  if u32Le s.natCap s.natCount then (s, fallbackSentinel32)
  else
    let idx := s.natCount.toNat
    let h := mkScratchHandle idx
    let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
         ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
    (⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np.setIfInBounds idx n, so, sb,
      ec, ecap, rth, slc, slcap, exc, excap, nc + (1 : UInt32), ncap, soc, socap, sbc, sbcap, hc, sm, se⟩, h)

def writeSliceLoop (src : Array UInt32) (dstBase : Nat) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else
      let w := (src.getD i (0 : UInt32)) ||| (0 : UInt32)
      writeSliceLoop src dstBase rem (i + 1) (dst.setIfInBounds (dstBase + i) w)

/-- Allocate a scratch level slice (bit 25 of `start` = 1 marks scratch pool!). -/
def allocLvlSlice (s : ScratchExprSoA) (us : Array LevelId) : ScratchExprSoA × UInt32 :=
  let need := us.size
  if !Nat.ble (s.lvlSliceCount.toNat + need) s.lvlSliceCap.toNat || !Nat.blt need 64 then
    (s, fallbackSentinel32)
  else if !Nat.blt s.lvlSliceCount.toNat 0x02000000 then
    (s, fallbackSentinel32)
  else
    let start := s.lvlSliceCount.toNat
    -- Bit 25 (`0x02000000`) inside the 26-bit `start` field marks scratch `lvlSlices`!
    let packed := packLvlSlice (start ||| 0x02000000) need
    let ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
         ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩ := s
    let sl' := writeSliceLoop us start need 0 sl
    (⟨inf, x0, x1, hs, lo, hi, sl', e0, e1, np, so, sb,
      ec, ecap, rth, slc + UInt32.ofNat need, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩, packed)

end ScratchExprSoA

/-! ## Unified Worker View (`ConIxArena` = `ConIxEnvBox` + `ScratchLevelSoA` + `ScratchExprSoA`) -/

/-- Unified two-tier arena accessed by a `PhaseB` worker: read-only `envBox`
(`bit 29 = 0`, `PROT_READ`) plus private mutable `scratchLvls`/`scratchExprs`
(`bit 29 = 1`, `O(1)` reset). -/
structure ConIxArena where
  envBox       : ConIxEnvBox
  scratchLvls  : ScratchLevelSoA
  scratchExprs : ScratchExprSoA
  deriving Inhabited

namespace ConIxArena

def ofEnv (env : ConIxEnv) (scratchExprCap : Nat := 16384) (scratchLvlCap : Nat := 4096) : ConIxArena :=
  { envBox       := ConIxEnvBox.wrap env
    scratchLvls  := ScratchLevelSoA.empty scratchLvlCap
    scratchExprs := ScratchExprSoA.empty scratchExprCap }

@[inline] def env (a : ConIxArena) : ConIxEnv := a.envBox.get

@[inline] def resetBump (a : ConIxArena) : ConIxArena :=
  let eb := a.envBox; let sl := a.scratchLvls; let se := a.scratchExprs
  ⟨eb, sl.resetBump, se.resetBump⟩

@[inline] def clearStamps (a : ConIxArena) : ConIxArena :=
  let eb := a.envBox; let sl := a.scratchLvls; let se := a.scratchExprs
  ⟨eb, sl.clearStamps, se.clearStamps⟩

@[inline] def beginSubstMemo (a : ConIxArena) : ConIxArena :=
  let ⟨eb, sl, se⟩ := a
  ⟨eb, sl, se.beginSubstMemo⟩

@[inline] def substMemoGet (a : ConIxArena) (key : UInt64) : ExprId :=
  a.scratchExprs.substMemoGet key

@[inline] def substMemoPut (a : ConIxArena) (key : UInt64) (val : ExprId) : ConIxArena :=
  let ⟨eb, sl, se⟩ := a
  ⟨eb, sl, se.substMemoPut key val⟩

@[inline] def needsReset (a : ConIxArena) : Bool :=
  a.scratchLvls.needsReset || a.scratchExprs.needsReset

/-- Hard-full scratch capacity guard (strictly tighter than the 75% inter-task `needsReset`
watermark so mid-task bailouts never trigger on healthy tasks, while immediately aborting
spin-loops when scratch is genuinely exhausted!). -/
@[inline] def isScratchFull (a : ConIxArena) : Bool :=
  let s := a.scratchExprs
  let sl := a.scratchLvls
  (u32Lt (32 : UInt32) s.exprCap && u32Le (s.exprCap - (32 : UInt32)) s.exprCount) ||
  (u32Lt (16 : UInt32) s.extraCap && u32Le (s.extraCap - (16 : UInt32)) s.extraCount) ||
  (u32Lt (32 : UInt32) s.lvlSliceCap && u32Le (s.lvlSliceCap - (32 : UInt32)) s.lvlSliceCount) ||
  (u32Lt (16 : UInt32) sl.cap && u32Le (sl.cap - (16 : UInt32)) sl.count)

/-! ### Uniform O(1) level readers (single bit-29 branch) -/

@[inline] def lvlInfo (a : ConIxArena) (u : LevelId) : UInt32 :=
  (if isScratchHandle u then a.scratchLvls.infoAt (scratchIndex u)
   else a.env.levels.infoAt u.toNat) ||| (0 : UInt32)

@[inline] def lvlTag (a : ConIxArena) (u : LevelId) : UInt32 := lvlInfoTag (a.lvlInfo u)
@[inline] def lvlFlags (a : ConIxArena) (u : LevelId) : UInt32 := lvlInfoFlags (a.lvlInfo u)
@[inline] def lvlHasParam (a : ConIxArena) (u : LevelId) : Bool := (a.lvlFlags u &&& lflagHasParam) != (0 : UInt32)
@[inline] def lvlIsAlwaysZero (a : ConIxArena) (u : LevelId) : Bool := (a.lvlFlags u &&& lflagAlwaysZero) != (0 : UInt32)
@[inline] def lvlIsNeverZero (a : ConIxArena) (u : LevelId) : Bool := (a.lvlFlags u &&& lflagNeverZero) != (0 : UInt32)

@[inline] def lvlArg0 (a : ConIxArena) (u : LevelId) : UInt32 :=
  (if isScratchHandle u then a.scratchLvls.arg0At (scratchIndex u)
   else a.env.levels.arg0At u.toNat) ||| (0 : UInt32)

@[inline] def lvlArg1 (a : ConIxArena) (u : LevelId) : UInt32 :=
  (if isScratchHandle u then a.scratchLvls.arg1At (scratchIndex u)
   else a.env.levels.arg1At u.toNat) ||| (0 : UInt32)

/-! ### Uniform O(1) expression readers (single bit-29 branch) -/

@[inline] def exprInfo (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.infoAt (scratchIndex e)
   else a.env.exprs.infoAt e) ||| (0 : UInt32)

@[inline] def exprTag (a : ConIxArena) (e : ExprId) : UInt32 := infoTag (a.exprInfo e)
@[inline] def exprHasFVar (a : ConIxArena) (e : ExprId) : Bool := infoHasFVar (a.exprInfo e)
@[inline] def exprHasLP (a : ConIxArena) (e : ExprId) : Bool := infoHasLP (a.exprInfo e)
@[inline] def exprHasLetProj (a : ConIxArena) (e : ExprId) : Bool := infoHasLetProj (a.exprInfo e)
@[inline] def exprIsProofFast (a : ConIxArena) (e : ExprId) : Bool := infoIsProofFast (a.exprInfo e)
@[inline] def exprPwCode (a : ConIxArena) (e : ExprId) : UInt32 := infoPwCode (a.exprInfo e)
@[inline] def exprBVarBound (a : ConIxArena) (e : ExprId) : UInt32 := infoBVarBound (a.exprInfo e)

@[inline] def exprArg0 (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.arg0At (scratchIndex e)
   else a.env.exprs.arg0At e) ||| (0 : UInt32)

@[inline] def exprArg1 (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.arg1At (scratchIndex e)
   else a.env.exprs.arg1At e) ||| (0 : UInt32)

@[inline] def exprHash (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.hashAt (scratchIndex e)
   else a.env.exprs.hashAt e) ||| (0 : UInt32)

@[inline] def exprMaskLo (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.maskLoAt (scratchIndex e)
   else a.env.exprs.maskLoAt e) ||| (0 : UInt32)

@[inline] def exprMaskHi (a : ConIxArena) (e : ExprId) : UInt32 :=
  (if isScratchHandle e then a.scratchExprs.maskHiAt (scratchIndex e)
   else a.env.exprs.maskHiAt e) ||| (0 : UInt32)

/-- Exact `O(1)` closedness test: returns `true` iff `e` has zero loose `bvar`s,
handling BOTH the 64-bit `(bvarMaskLo, bvarMaskHi)` fast path AND depth-`≥ 64` closed terms
where sticky bit 63 remained set while `bvarBound16` decremented cleanly to `0`! -/
@[inline] def isClosedExact (a : ConIxArena) (e : ExprId) : Bool :=
  (a.exprMaskLo e ||| a.exprMaskHi e) == (0 : UInt32) || a.exprBVarBound e == (0 : UInt32)

@[inline] def extra0At (a : ConIxArena) (h : UInt32) : UInt32 :=
  (if isScratchHandle h then a.scratchExprs.extra0.getD (scratchIndex h) (0 : UInt32)
   else a.env.exprs.extra0.getD h.toNat (0 : UInt32)) ||| (0 : UInt32)

@[inline] def extra1At (a : ConIxArena) (h : UInt32) : UInt32 :=
  (if isScratchHandle h then a.scratchExprs.extra1.getD (scratchIndex h) (0 : UInt32)
   else a.env.exprs.extra1.getD h.toNat (0 : UInt32)) ||| (0 : UInt32)

@[inline] def natPoolAt (a : ConIxArena) (h : UInt32) : Nat :=
  if isScratchHandle h then a.scratchExprs.natPool.getD (scratchIndex h) 0
  else a.env.exprs.natPool.getD h.toNat 0

@[inline] def exprNatVal (a : ConIxArena) (e : ExprId) : Nat :=
  let t := a.exprTag e
  if t == etagNatImm then
    (a.exprArg0 e).toNat + ((a.exprArg1 e).toNat <<< 32)
  else if t == etagNatBig then
    a.natPoolAt (a.exprArg0 e)
  else 0

@[inline] def lvlSliceElemAt (a : ConIxArena) (packedSlice : UInt32) (i : Nat) : LevelId :=
  let rawStart := lvlSliceStart packedSlice
  if Nat.ble 0x02000000 rawStart then
    let locStart := rawStart - 0x02000000
    (a.scratchExprs.lvlSlices.getD (locStart + i) (0 : UInt32)) ||| (0 : UInt32)
  else
    (a.env.exprs.lvlSlices.getD (rawStart + i) (0 : UInt32)) ||| (0 : UInt32)

/-- Number of universe levels attached to a constant application node (`etagConst0`/`1`/multi). -/
@[inline] def exprConstLvlCount (a : ConIxArena) (e : ExprId) : Nat :=
  let t := a.exprTag e
  if t == etagConst0 then 0
  else if t == etagConst1 then 1
  else if t == etagConst then lvlSliceLen (a.exprArg1 e)
  else 0

/-- Read the `i`-th universe level of a constant node (`etagConst0`/`1`/multi). -/
@[inline] def exprConstLvlAt (a : ConIxArena) (e : ExprId) (i : Nat) : LevelId :=
  let t := a.exprTag e
  if t == etagConst1 then a.exprArg1 e
  else if t == etagConst then a.lvlSliceElemAt (a.exprArg1 e) i
  else (0 : UInt32)

/-! ### Worker-local (`PhaseB`) Level & Expression Constructors (zero PhaseA writes!) -/

def mkLvlRaw (a : ConIxArena) (tag x y flags epoch : UInt32) : ConIxArena × LevelId :=
  -- Fast read-only probe into PhaseA level table when both children are PhaseA handles
  let inEnv := ((x ||| y) &&& (0xE0000000 : UInt32)) == (0 : UInt32)
  if inEnv then
    let key := packTagPair29 tag.toUInt8 x y
    let hit := a.env.levels.hc.getRaw key
    if hit != notFound32 && Nat.blt hit.toNat a.env.levels.size &&
        a.env.levels.tagAt hit.toNat == tag &&
        a.env.levels.arg0At hit.toNat == x &&
        a.env.levels.arg1At hit.toNat == y then
      (a, hit)
    else
      let ⟨eb, sl, se⟩ := a
      let (sl', id) := sl.internRaw tag x y flags epoch
      (⟨eb, sl', se⟩, id)
  else
    let ⟨eb, sl, se⟩ := a
    let (sl', id) := sl.internRaw tag x y flags epoch
    (⟨eb, sl', se⟩, id)

@[inline] def mkLvlZero (a : ConIxArena) : ConIxArena × LevelId := (a, 0)

@[inline] def mkLvlSucc (a : ConIxArena) (u epoch : UInt32) : ConIxArena × LevelId :=
  a.mkLvlRaw ltagSucc u 0 ((a.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero) epoch

@[inline] def mkLvlParam (a : ConIxArena) (p epoch : UInt32) : ConIxArena × LevelId :=
  a.mkLvlRaw ltagParam p 0 lflagHasParam epoch

def mkLvlMaxCore : Nat → ConIxArena → LevelId → LevelId → UInt32 → ConIxArena × LevelId
  | 0, a, u, v, epoch =>
    let fu := a.lvlFlags u
    let fv := a.lvlFlags v
    let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
    a.mkLvlRaw ltagMax u v fl epoch
  | fuel + 1, a, u, v, epoch =>
    if u == v then (a, u)
    else if a.lvlIsAlwaysZero u then (a, v)
    else if a.lvlIsAlwaysZero v then (a, u)
    else if a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc then
      let (a1, m) := mkLvlMaxCore fuel a (a.lvlArg0 u) (a.lvlArg0 v) epoch
      if isSentinel32 m then (a1, m) else a1.mkLvlSucc m epoch
    else
      let fu := a.lvlFlags u
      let fv := a.lvlFlags v
      let fl := (fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)
      a.mkLvlRaw ltagMax u v fl epoch

@[inline] def mkLvlMax (a : ConIxArena) (u v epoch : UInt32) : ConIxArena × LevelId :=
  mkLvlMaxCore 64 a u v epoch

def mkLvlIMax (a : ConIxArena) (u v epoch : UInt32) : ConIxArena × LevelId :=
  if a.lvlIsAlwaysZero v then (a, 0)
  else if a.lvlIsNeverZero v then a.mkLvlMax u v epoch
  else if a.lvlIsAlwaysZero u then (a, v)
  else if a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u) then (a, v)
  else if u == v then (a, u)
  else
    let fl := (a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam
    a.mkLvlRaw ltagIMax u v fl epoch

/-- Compute the 8-bit `pwCode8` zeroness datum of `LevelId u` directly on `ConIxArena`. -/
def lvlZeronessPwCodeGo (a : ConIxArena) : Nat → LevelId → UInt32
  | 0, _ => pwCodeOverflow
  | fuel + 1, u =>
    if a.lvlIsAlwaysZero u then pwCodeAlways
    else if a.lvlIsNeverZero u then pwCodeNever
    else
      let t := a.lvlTag u
      if t == ltagParam then pwCodeOfOne (a.lvlArg0 u)
      else if t == ltagIMax then lvlZeronessPwCodeGo a fuel (a.lvlArg1 u)
      else if t == ltagMax then
        let pa := lvlZeronessPwCodeGo a fuel (a.lvlArg0 u)
        if pa == pwCodeNever then pwCodeNever
        else pwCodeInter pa (lvlZeronessPwCodeGo a fuel (a.lvlArg1 u))
      else pwCodeOverflow

@[inline] def lvlZeronessPwCode (a : ConIxArena) (u : LevelId) : UInt32 :=
  lvlZeronessPwCodeGo a 64 u

/-- Intern a 2-operand scratch expression with local `EpochMap64` hash-consing (and
Phase-A read-only lookup when both operands live in `PhaseA`). -/
def mkScratchExpr2 (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32) :
    ConIxArena × ExprId :=
  let h := nonZeroHash32 h
  let canEnvProbe :=
    ((a0 ||| a1) &&& (0xE0000000 : UInt32)) == (0 : UInt32) &&
    u32Lt etag (14 : UInt32) &&
    infoPwCode info == pwCodeUnknown
  if canEnvProbe then
    let envKey := packTagPair29 etag.toUInt8 (a0 &&& scratchIdxMask32) (a1 &&& scratchIdxMask32)
    let envHit := a.env.exprs.hc.getRaw envKey
    if envHit != notFound32 && u32Lt envHit a.env.exprs.totalSize &&
        a.env.exprs.infoAt envHit == info &&
        a.env.exprs.arg0At envHit == a0 &&
        a.env.exprs.arg1At envHit == a1 then
      (a, envHit)
    else
      let locKey := packTagHash58 etag.toUInt8 (mix58 (packPair30 a0 a1) info.toUInt64)
      let locHit := a.scratchExprs.hc.getSessionRaw locKey epoch
      if locHit != notFound32 && isScratchHandle locHit then
        let li := scratchIndex locHit
        if Nat.blt li a.scratchExprs.exprCount.toNat &&
            a.scratchExprs.infoAt li == info &&
            a.scratchExprs.arg0At li == a0 &&
            a.scratchExprs.arg1At li == a1 then
          (a, locHit)
        else
          let ⟨eb, sl, se⟩ := a
          let (se1, id) := se.allocNode info a0 a1 h mLo mHi
          (⟨eb, sl, se1⟩, id)
      else
        let ⟨eb, sl, se⟩ := a
        let (se1, id) := se.allocNode info a0 a1 h mLo mHi
        if isSentinel32 id then (⟨eb, sl, se1⟩, id)
        else
          let se2 := se1.insertHc locKey id epoch
          (⟨eb, sl, se2⟩, id)
  else
    let locKey := packTagHash58 etag.toUInt8 (mix58 (packPair30 a0 a1) info.toUInt64)
    let locHit := a.scratchExprs.hc.getSessionRaw locKey epoch
    if locHit != notFound32 && isScratchHandle locHit then
      let li := scratchIndex locHit
      if Nat.blt li a.scratchExprs.exprCount.toNat &&
          a.scratchExprs.infoAt li == info &&
          a.scratchExprs.arg0At li == a0 &&
          a.scratchExprs.arg1At li == a1 then
        (a, locHit)
      else
        let ⟨eb, sl, se⟩ := a
        let (se1, id) := se.allocNode info a0 a1 h mLo mHi
        (⟨eb, sl, se1⟩, id)
    else
      let ⟨eb, sl, se⟩ := a
      let (se1, id) := se.allocNode info a0 a1 h mLo mHi
      if isSentinel32 id then (⟨eb, sl, se1⟩, id)
      else
        let se2 := se1.insertHc locKey id epoch
        (⟨eb, sl, se2⟩, id)

def mkBVar (a : ConIxArena) (idx epoch : UInt32) : ConIxArena × ExprId :=
  let (mLo, mHi) := singleBVarMask32 idx.toNat
  let info := packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)
  let h := mixHash32 (3 : UInt32) idx
  a.mkScratchExpr2 etagBVar idx (0 : UInt32) info h mLo mHi epoch

def mkFVar (a : ConIxArena) (fvarId domTy epoch : UInt32) (isPrf : Bool := false) :
    ConIxArena × ExprId :=
  let di := a.exprInfo domTy
  let info := packInfo etagFVar true (infoHasLP di) false isPrf pwCodeUnknown (0 : UInt32)
  a.mkScratchExpr2 etagFVar fvarId domTy info (1 : UInt32) (0 : UInt32) (0 : UInt32) epoch

def mkSort (a : ConIxArena) (u epoch : UInt32) : ConIxArena × ExprId :=
  let info := packInfo etagSort false (a.lvlHasParam u) false false pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (7 : UInt32) u
  a.mkScratchExpr2 etagSort u (0 : UInt32) info h (0 : UInt32) (0 : UInt32) epoch

def mkConst0 (a : ConIxArena) (cid epoch : UInt32) : ConIxArena × ExprId :=
  let m0 := a.env.consts.meta0At cid
  let pf := cmetaPropFlags m0
  let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (0 : UInt32)
  let info := packInfo etagConst0 false false false isPrf pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (11 : UInt32) cid
  a.mkScratchExpr2 etagConst0 cid (0 : UInt32) info h (0 : UInt32) (0 : UInt32) epoch

def mkConst1 (a : ConIxArena) (cid u epoch : UInt32) : ConIxArena × ExprId :=
  let m0 := a.env.consts.meta0At cid
  let pf := cmetaPropFlags m0
  let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (1 : UInt32)
  let info := packInfo etagConst1 false (a.lvlHasParam u) false isPrf pwCodeUnknown (0 : UInt32)
  let h := mixHash32 (13 : UInt32) (mixHash32 cid u)
  a.mkScratchExpr2 etagConst1 cid u info h (0 : UInt32) (0 : UInt32) epoch

def mkConst (a : ConIxArena) (cid : ConstId) (us : Array LevelId) (epoch : UInt32) :
    ConIxArena × ExprId :=
  if Nat.beq us.size 0 then a.mkConst0 cid epoch
  else if Nat.beq us.size 1 then a.mkConst1 cid (us.getD 0 (0 : UInt32)) epoch
  else
    let ⟨eb, sl, se⟩ := a
    let (se1, packed) := se.allocLvlSlice us
    let a1 : ConIxArena := ⟨eb, sl, se1⟩
    if isSentinel32 packed then (a1, packed)
    else
      let rec anyLP : Nat → Nat → Bool
        | 0, _ => false
        | rem + 1, i =>
          if Nat.ble us.size i then false
          else if a1.lvlHasParam (us.getD i (0 : UInt32)) then true
          else anyLP rem (i + 1)
      let rec hashUs : Nat → Nat → UInt32 → UInt32
        | 0, _, acc => acc
        | rem + 1, i, acc =>
          if Nat.ble us.size i then acc
          else hashUs rem (i + 1) (mixHash32 acc (us.getD i (0 : UInt32)))
      let m0 := a1.env.consts.meta0At cid
      let pf := cmetaPropFlags m0
      let isPrf := (pf &&& pflagAlwaysProp) != (0 : UInt32) &&
        Nat.beq us.size (cmetaNumLvls m0).toNat
      let info := packInfo etagConst false (anyLP us.size 0) false isPrf pwCodeUnknown (0 : UInt32)
      let h := hashUs us.size 0 (mixHash32 (17 : UInt32) cid)
      let ⟨eb2, sl2, se2⟩ := a1
      let (se3, id) := se2.allocNode info cid packed h (0 : UInt32) (0 : UInt32)
      (⟨eb2, sl2, se3⟩, id)

def mkApp (a : ConIxArena) (fn arg epoch : UInt32) : ConIxArena × ExprId :=
  let fi := a.exprInfo fn
  let ai := a.exprInfo arg
  let hasFV := infoHasFVar fi || infoHasFVar ai
  let hasLP := infoHasLP fi || infoHasLP ai
  let hasLPj := infoHasLetProj fi || infoHasLetProj ai
  let isPrf := infoIsProofFast fi
  let bvb := u32Max (infoBVarBound fi) (infoBVarBound ai)
  let mLo := a.exprMaskLo fn ||| a.exprMaskLo arg
  let mHi := a.exprMaskHi fn ||| a.exprMaskHi arg
  let info := packInfo etagApp hasFV hasLP hasLPj isPrf pwCodeUnknown bvb
  a.mkScratchExpr2 etagApp fn arg info (1 : UInt32) mLo mHi epoch

def mkLam (a : ConIxArena) (domTy body pwCode epoch : UInt32) : ConIxArena × ExprId :=
  let di := a.exprInfo domTy
  let bi := a.exprInfo body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  -- Unapplied `λ` prop-ness is checked directly on `etagLam && pwCode == pwCodeAlways`
  -- so `mkApp` never propagates `isProofFast` through an applied `λ` (`PropRead.proofPW`).
  let isPrf := false
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let (sLo, sHi) := shiftBinderMask32 (a.exprMaskLo body) (a.exprMaskHi body)
  let mLo := a.exprMaskLo domTy ||| sLo
  let mHi := a.exprMaskHi domTy ||| sHi
  let info := packInfo etagLam hasFV hasLP hasLPj isPrf pwCode bvb
  a.mkScratchExpr2 etagLam domTy body info (1 : UInt32) mLo mHi epoch

def mkForallE (a : ConIxArena) (domTy body pwCode epoch : UInt32) : ConIxArena × ExprId :=
  let di := a.exprInfo domTy
  let bi := a.exprInfo body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let (sLo, sHi) := shiftBinderMask32 (a.exprMaskLo body) (a.exprMaskHi body)
  let mLo := a.exprMaskLo domTy ||| sLo
  let mHi := a.exprMaskHi domTy ||| sHi
  let info := packInfo etagForallE hasFV hasLP hasLPj false pwCode bvb
  a.mkScratchExpr2 etagForallE domTy body info (1 : UInt32) mLo mHi epoch

def mkLetE (a : ConIxArena) (ty val body epoch : UInt32) : ConIxArena × ExprId :=
  let ⟨eb, sl, se⟩ := a
  let (se1, ex) := se.allocExtra val body
  let a1 : ConIxArena := ⟨eb, sl, se1⟩
  if isSentinel32 ex then (a1, ex)
  else
    let ti := a1.exprInfo ty
    let vi := a1.exprInfo val
    let bi := a1.exprInfo body
    let hasFV := infoHasFVar ti || infoHasFVar vi || infoHasFVar bi
    let hasLP := infoHasLP ti || infoHasLP vi || infoHasLP bi
    let bvb := u32Max (u32Max (infoBVarBound ti) (infoBVarBound vi)) (satPred16 (infoBVarBound bi))
    let (sLo, sHi) := shiftBinderMask32 (a1.exprMaskLo body) (a1.exprMaskHi body)
    let mLo := a1.exprMaskLo ty ||| a1.exprMaskLo val ||| sLo
    let mHi := a1.exprMaskHi ty ||| a1.exprMaskHi val ||| sHi
    let info := packInfo etagLetE hasFV hasLP true false pwCodeUnknown bvb
    a1.mkScratchExpr2 etagLetE ty ex info (1 : UInt32) mLo mHi epoch

def mkNatLit (a : ConIxArena) (n : Nat) (epoch : UInt32) : ConIxArena × ExprId :=
  if Nat.blt n 0x10000000000000000 then
    let lo := UInt32.ofNat n
    let hi := UInt32.ofNat (n >>> 32)
    let info := packInfo etagNatImm false false false false pwCodeUnknown (0 : UInt32)
    let h := mixHash32 (37 : UInt32) (mixHash32 lo hi)
    a.mkScratchExpr2 etagNatImm lo hi info h (0 : UInt32) (0 : UInt32) epoch
  else
    let ⟨eb, sl, se⟩ := a
    let (se1, ph) := se.allocNat n
    if isSentinel32 ph then (⟨eb, sl, se1⟩, ph)
    else
      let info := packInfo etagNatBig false false false false pwCodeUnknown (0 : UInt32)
      let h := mixHash32 (41 : UInt32) (UInt32.ofNat n)
      let (se2, id) := se1.allocNode info ph (0 : UInt32) h (0 : UInt32) (0 : UInt32)
      (⟨eb, sl, se2⟩, id)

def mkProj (a : ConIxArena) (structCid fieldIdx sub epoch : UInt32) : ConIxArena × ExprId :=
  let si := a.exprInfo sub
  let info := packInfo etagProj (infoHasFVar si) (infoHasLP si) true false pwCodeUnknown (infoBVarBound si)
  let locKey := packTagHash58 etagProj.toUInt8 (mix58 (packPair30 structCid sub) fieldIdx.toUInt64)
  let locHit := a.scratchExprs.hc.getSessionRaw locKey epoch
  if locHit != notFound32 && isScratchHandle locHit &&
      Nat.blt (scratchIndex locHit) a.scratchExprs.exprCount.toNat &&
      a.scratchExprs.infoAt (scratchIndex locHit) == info &&
      a.scratchExprs.arg0At (scratchIndex locHit) == structCid &&
      a.extra0At (a.scratchExprs.arg1At (scratchIndex locHit)) == fieldIdx &&
      a.extra1At (a.scratchExprs.arg1At (scratchIndex locHit)) == sub then
    (a, locHit)
  else
    let mLo := a.exprMaskLo sub
    let mHi := a.exprMaskHi sub
    let ⟨eb, sl, se⟩ := a
    let (se1, ex) := se.allocExtra fieldIdx sub
    if isSentinel32 ex then (⟨eb, sl, se1⟩, ex)
    else
      let (se2, id) := se1.allocNode info structCid ex (1 : UInt32) mLo mHi
      if isSentinel32 id then (⟨eb, sl, se2⟩, id)
      else
        let se3 := se2.insertHc locKey id epoch
        (⟨eb, sl, se3⟩, id)

@[inline] def strOffAt (a : ConIxArena) (h : UInt32) : UInt32 :=
  (if isScratchHandle h then a.scratchExprs.strOff.getD (scratchIndex h) (0 : UInt32)
   else a.env.exprs.strOff.getD h.toNat (0 : UInt32)) ||| (0 : UInt32)

@[inline] def strByteAt (a : ConIxArena) (isScratch : Bool) (idx : Nat) : UInt8 :=
  (if isScratch then a.scratchExprs.strBytes.getD idx (0 : UInt8)
   else a.env.exprs.strBytes.getD idx (0 : UInt8)) ||| (0 : UInt8)

def strBytesEqLoop (a : ConIxArena) (s1Scr s2Scr : Bool) (o1 o2 len : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble len i then true
    else if a.strByteAt s1Scr (o1 + i) != a.strByteAt s2Scr (o2 + i) then false
    else strBytesEqLoop a s1Scr s2Scr o1 o2 len rem (i + 1)

/-- Zero-`String` UTF-8 byte equality for two `etagStrLit` handles. -/
def strLitEq (a : ConIxArena) (e1 e2 : ExprId) : Bool :=
  if a.exprTag e1 != etagStrLit || a.exprTag e2 != etagStrLit then false
  else
    let l1 := a.exprArg1 e1
    let l2 := a.exprArg1 e2
    if l1 != l2 then false
    else
      let h1 := a.exprArg0 e1
      let h2 := a.exprArg0 e2
      let o1 := (a.strOffAt h1).toNat
      let o2 := (a.strOffAt h2).toNat
      strBytesEqLoop a (isScratchHandle h1) (isScratchHandle h2) o1 o2 l1.toNat l1.toNat 0

def writeScratchBytesLoop (src : Array UInt8) (dstBase : Nat) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if Nat.ble src.size i then dst
    else
      let b := (src.getD i (0 : UInt8)) ||| (0 : UInt8)
      writeScratchBytesLoop src dstBase rem (i + 1) (dst.setIfInBounds (dstBase + i) b)

/-- Intern raw UTF-8 bytes as a worker-local `etagStrLit` in `ScratchExprSoA` (zero `String`). -/
def mkStrLit (a : ConIxArena) (bs : Array UInt8) (epoch : UInt32) : ConIxArena × ExprId :=
  let len := bs.size
  if u32Le a.scratchExprs.strOffCap a.scratchExprs.strOffCount ||
      !Nat.ble (a.scratchExprs.strByteCount.toNat + len) a.scratchExprs.strByteCap.toNat then
    (a, fallbackSentinel32)
  else
    let eb := a.envBox; let sl := a.scratchLvls; let se := a.scratchExprs
    let offIdx := se.strOffCount.toNat
    let byteStart := se.strByteCount.toNat
    let offHandle := mkScratchHandle offIdx
    let inf := se.info; let x0 := se.arg0; let x1 := se.arg1; let hs := se.hash32
    let lo := se.bvarMaskLo; let hi := se.bvarMaskHi; let sls := se.lvlSlices
    let e0 := se.extra0; let e1 := se.extra1; let np := se.natPool
    let so := se.strOff; let sb := se.strBytes
    let ec := se.exprCount; let ecap := se.exprCap; let rth := se.resetThresh
    let slc := se.lvlSliceCount; let slcap := se.lvlSliceCap
    let exc := se.extraCount; let excap := se.extraCap
    let nc := se.natCount; let ncap := se.natCap
    let soc := se.strOffCount; let socap := se.strOffCap
    let sbc := se.strByteCount; let sbcap := se.strByteCap
    let hc := se.hc; let sm := se.substMemo; let sep := se.substEpoch
    let se1 : ScratchExprSoA :=
      ⟨inf, x0, x1, hs, lo, hi, sls, e0, e1, np,
       so.setIfInBounds offIdx (UInt32.ofNat byteStart),
       writeScratchBytesLoop bs byteStart len 0 sb,
       ec, ecap, rth, slc, slcap, exc, excap, nc, ncap,
       soc + (1 : UInt32), socap, sbc + UInt32.ofNat len, sbcap, hc, sm, sep⟩
    let info := packInfo etagStrLit false false false false pwCodeUnknown (0 : UInt32)
    let h := ConIxEnv.hashBytesU8Loop bs len 0 (mixHash32 (47 : UInt32) (UInt32.ofNat len))
    let (se2, id) := se1.allocNode info offHandle (UInt32.ofNat len) h (0 : UInt32) (0 : UInt32)
    let _ := epoch
    (⟨eb, sl, se2⟩, id)

/-! ## Specification / Verification Hooks (`toLevel`, `toExpr`, `toHExpr`, `wellFormed`)

Used by Track 3 (`IxCK.ConIx.Verify.*`) and Track 2 (`Fallback.lean`);
never invoked in `IxCC`'s hot fast path. -/

/-- Decode a `LevelId` from `ConIxArena` into `Ix.Kernel.Level`. -/
def toLevel : Nat → ConIxArena → LevelId → Level
  | 0, _, _ => .zero
  | fuel + 1, a, u =>
    let t := a.lvlTag u
    if t == ltagZero then .zero
    else if t == ltagSucc then .succ (toLevel fuel a (a.lvlArg0 u))
    else if t == ltagMax then .max (toLevel fuel a (a.lvlArg0 u)) (toLevel fuel a (a.lvlArg1 u))
    else if t == ltagIMax then .imax (toLevel fuel a (a.lvlArg0 u)) (toLevel fuel a (a.lvlArg1 u))
    else if t == ltagParam then .param (a.lvlArg0 u).toNat
    else .zero

/-- Fail-closed `Option` decoder for `LevelId`: returns `none` on fuel exhaustion or invalid tag
(closes silent `Level.zero` truncation). -/
def toLevel? : Nat → ConIxArena → LevelId → Option Level
  | 0, _, _ => none
  | fuel + 1, a, u =>
    let t := a.lvlTag u
    if t == ltagZero then some .zero
    else if t == ltagSucc then
      match toLevel? fuel a (a.lvlArg0 u) with
      | some l => some (.succ l)
      | none => none
    else if t == ltagMax then
      match toLevel? fuel a (a.lvlArg0 u), toLevel? fuel a (a.lvlArg1 u) with
      | some l0, some l1 => some (.max l0 l1)
      | _, _ => none
    else if t == ltagIMax then
      match toLevel? fuel a (a.lvlArg0 u), toLevel? fuel a (a.lvlArg1 u) with
      | some l0, some l1 => some (.imax l0 l1)
      | _, _ => none
    else if t == ltagParam then some (.param (a.lvlArg0 u).toNat)
    else none

def toLevelListLoop? (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) (len : Nat) :
    Nat → Nat → List Level → Option (List Level)
  | 0, _, acc => some acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble len i then some acc.reverse
    else
      match a.toLevel? lvlFuel (a.exprConstLvlAt e i) with
      | some l => toLevelListLoop? lvlFuel a e len rem (i + 1) (l :: acc)
      | none => none

def toConstLevels? (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) : Option (List Level) :=
  let n := a.exprConstLvlCount e
  toLevelListLoop? lvlFuel a e n n 0 []

def toLevelListLoop (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) (len : Nat) :
    Nat → Nat → List Level → List Level
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble len i then acc.reverse
    else toLevelListLoop lvlFuel a e len rem (i + 1) (a.toLevel lvlFuel (a.exprConstLvlAt e i) :: acc)

def toConstLevels (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) : List Level :=
  let n := a.exprConstLvlCount e
  toLevelListLoop lvlFuel a e n n 0 []

/-- Spec-only UTF-8 string decoder for `etagStrLit` (never called in `IxCC` hot path). -/
def strLitBytesLoop (a : ConIxArena) (isScr : Bool) (off len : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else strLitBytesLoop a isScr off len rem (i + 1) (acc.push (a.strByteAt isScr (off + i)))

def strLitToString (a : ConIxArena) (e : ExprId) : String :=
  let h := a.exprArg0 e
  let len := (a.exprArg1 e).toNat
  let off := (a.strOffAt h).toNat
  let bs := strLitBytesLoop a (isScratchHandle h) off len len 0 ByteArray.empty
  match String.fromUTF8? bs with
  | some s => s
  | none => ""

/-- Decode an `ExprId` from `ConIxArena` into `Ix.Kernel.Expr .anon`. -/
def toExpr (lvlFuel : Nat := 256) : Nat → ConIxArena → ExprId → Expr .anon
  | 0, _, _ => .sort .zero
  | fuel + 1, a, e =>
    let t := a.exprTag e
    let a0 := a.exprArg0 e
    let a1 := a.exprArg1 e
    if t == etagBVar then .bvar a0.toNat
    else if t == etagFVar then .fvar a0.toNat (toExpr lvlFuel fuel a a1)
    else if t == etagSort then .sort (a.toLevel lvlFuel a0)
    else if isConstTag t then .const (a.env.keyOfCid a0) (a.toConstLevels lvlFuel e)
    else if t == etagApp then .app (toExpr lvlFuel fuel a a0) (toExpr lvlFuel fuel a a1)
    else if t == etagLam then
      .lam (toExpr lvlFuel fuel a a0) (toExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagForallE then
      .forallE (toExpr lvlFuel fuel a a0) (toExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagLetE then
      .letE (toExpr lvlFuel fuel a a0)
            (toExpr lvlFuel fuel a (a.extra0At a1))
            (toExpr lvlFuel fuel a (a.extra1At a1))
            { nonDep := false }
    else if isNatTag t then .lit (.natVal (a.exprNatVal e))
    else if t == etagStrLit then .lit (.strVal (a.strLitToString e))
    else if t == etagProj then
      .proj (a.env.keyOfCid a0) (a.extra0At a1).toNat (toExpr lvlFuel fuel a (a.extra1At a1))
    else .sort .zero

/-- Decode an `ExprId` from `ConIxArena` into `Ix.Kernel.HExpr .anon`. -/
def toHExpr (lvlFuel : Nat := 256) : Nat → ConIxArena → ExprId → HExpr .anon
  | 0, _, _ => HExpr.mkSort .zero
  | fuel + 1, a, e =>
    let t := a.exprTag e
    let a0 := a.exprArg0 e
    let a1 := a.exprArg1 e
    if t == etagBVar then HExpr.mkBVar a0.toNat
    else if t == etagFVar then HExpr.mkFVar a0.toNat (toHExpr lvlFuel fuel a a1)
    else if t == etagSort then HExpr.mkSort (a.toLevel lvlFuel a0)
    else if isConstTag t then HExpr.mkConst (a.env.keyOfCid a0) (a.toConstLevels lvlFuel e)
    else if t == etagApp then HExpr.mkApp (toHExpr lvlFuel fuel a a0) (toHExpr lvlFuel fuel a a1)
    else if t == etagLam then
      HExpr.mkLam (toHExpr lvlFuel fuel a a0) (toHExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagForallE then
      HExpr.mkForallE (toHExpr lvlFuel fuel a a0) (toHExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagLetE then
      HExpr.mkLetE (toHExpr lvlFuel fuel a a0)
                   (toHExpr lvlFuel fuel a (a.extra0At a1))
                   (toHExpr lvlFuel fuel a (a.extra1At a1))
                   { nonDep := false }
    else if isNatTag t then HExpr.mkLit (.natVal (a.exprNatVal e))
    else if t == etagStrLit then HExpr.mkLit (.strVal (a.strLitToString e))
    else if t == etagProj then
      HExpr.mkProj (a.env.keyOfCid a0) (a.extra0At a1).toNat (toHExpr lvlFuel fuel a (a.extra1At a1))
    else HExpr.mkSort .zero

/-- Fail-closed `Option` decoder for `ExprId → HExpr .anon`: returns `none` on fuel exhaustion,
invalid tag, or `toLevel? = none` (closes silent `Sort 0` / `Level.zero` truncation). -/
def toHExpr? (lvlFuel : Nat := 256) : Nat → ConIxArena → ExprId → Option (HExpr .anon)
  | 0, _, _ => none
  | fuel + 1, a, e =>
    let t := a.exprTag e
    let a0 := a.exprArg0 e
    let a1 := a.exprArg1 e
    if t == etagBVar then some (HExpr.mkBVar a0.toNat)
    else if t == etagFVar then
      match toHExpr? lvlFuel fuel a a1 with
      | some tyH => some (HExpr.mkFVar a0.toNat tyH)
      | none => none
    else if t == etagSort then
      match a.toLevel? lvlFuel a0 with
      | some l => some (HExpr.mkSort l)
      | none => none
    else if isConstTag t then
      match a.toConstLevels? lvlFuel e with
      | some ls => some (HExpr.mkConst (a.env.keyOfCid a0) ls)
      | none => none
    else if t == etagApp then
      match toHExpr? lvlFuel fuel a a0, toHExpr? lvlFuel fuel a a1 with
      | some fH, some xH => some (HExpr.mkApp fH xH)
      | _, _ => none
    else if t == etagLam then
      match toHExpr? lvlFuel fuel a a0, toHExpr? lvlFuel fuel a a1 with
      | some tyH, some bH => some (HExpr.mkLam tyH bH { pw := decodePwCode8 (a.exprPwCode e) })
      | _, _ => none
    else if t == etagForallE then
      match toHExpr? lvlFuel fuel a a0, toHExpr? lvlFuel fuel a a1 with
      | some tyH, some bH => some (HExpr.mkForallE tyH bH { pw := decodePwCode8 (a.exprPwCode e) })
      | _, _ => none
    else if t == etagLetE then
      match toHExpr? lvlFuel fuel a a0,
            toHExpr? lvlFuel fuel a (a.extra0At a1),
            toHExpr? lvlFuel fuel a (a.extra1At a1) with
      | some tyH, some vH, some bH => some (HExpr.mkLetE tyH vH bH { nonDep := false })
      | _, _, _ => none
    else if isNatTag t then some (HExpr.mkLit (.natVal (a.exprNatVal e)))
    else if t == etagStrLit then some (HExpr.mkLit (.strVal (a.strLitToString e)))
    else if t == etagProj then
      match toHExpr? lvlFuel fuel a (a.extra1At a1) with
      | some sH => some (HExpr.mkProj (a.env.keyOfCid a0) (a.extra0At a1).toNat sH)
      | none => none
    else none

end ConIxArena

/-- Structural well-formedness invariant of `ConstSoA`: equal column lengths,
sticky bit 63 in `npMaskHi`, and strict body-leak barrier (`canUnfold = 0 → valOrOff = 0`
and non-`defn` constants NEVER store a value). -/
def ConstSoA.wellFormed (cs : ConstSoA) : Prop :=
  let n := cs.meta0.size
  cs.typeId.size = n ∧
  cs.valOrOff.size = n ∧
  cs.aux0.size = n ∧
  cs.aux1.size = n ∧
  cs.declLimit.size = n ∧
  cs.npMaskLo.size = n ∧
  cs.npMaskHi.size = n ∧
  cs.maxDepKey.size = n ∧
  cs.capsSnap.size = n ∧
  ∀ i : Nat, i < n →
    let m := cs.meta0[i]!
    ((cs.npMaskHi[i]!) &&& (0x80000000 : UInt32)) ≠ (0 : UInt32) ∧
    ((cmetaKind m ≠ ckindDefn ∨ cmetaCanUnfold m = false) → cs.valOrOff[i]! = nullHandle)

/-- Structural well-formedness invariant of `ConIxEnv` (`PhaseA`). -/
def ConIxEnv.wellFormed (env : ConIxEnv) : Prop :=
  0 < env.levels.info.size ∧
  env.levels.arg0.size = env.levels.info.size ∧
  env.levels.arg1.size = env.levels.info.size ∧
  env.levels.tagAt 0 = ltagZero ∧
  2 ≤ env.exprs.totalSize.toNat ∧
  env.exprs.totalSize.toNat < maxPhaseAHandles ∧
  infoIsProofFast (env.exprs.infoAt blankHandle) = true ∧
  env.consts.wellFormed

/-- Structural well-formedness invariant of `ConIxArena` (`PhaseA` + `PhaseB` scratch). -/
def ConIxArena.wellFormed (a : ConIxArena) (epoch : UInt32) : Prop :=
  a.env.wellFormed ∧
  a.scratchLvls.count.toNat ≤ a.scratchLvls.cap.toNat ∧
  a.scratchLvls.info.size = a.scratchLvls.cap.toNat ∧
  a.scratchLvls.arg0.size = a.scratchLvls.cap.toNat ∧
  a.scratchLvls.arg1.size = a.scratchLvls.cap.toNat ∧
  a.scratchLvls.hc.WellFormed ∧
  a.scratchLvls.hc.StampsBounded epoch ∧
  2 ≤ a.scratchExprs.exprCount.toNat ∧
  a.scratchExprs.exprCount.toNat ≤ a.scratchExprs.exprCap.toNat ∧
  a.scratchExprs.info.size = a.scratchExprs.exprCap.toNat ∧
  a.scratchExprs.hc.WellFormed ∧
  a.scratchExprs.hc.StampsBounded epoch

end Ix.ConIx
