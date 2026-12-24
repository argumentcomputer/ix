module

public import IxCK.Experimental.X86.Table

@[expose] public section

/-!
# Arena-Indexed, Hash-Consed DAG Representation (`IxCK.Experimental.X86.Arena`)

Pure, total, `USize`-free, `String`-free, Structure-of-Arrays (SoA) DAG arena for
universe levels, kernel expressions, and dense-indexed global environments.

Key properties for `IxCC-x86 --rc on --opt --nat-cells`:
* **O(1) structural equality without `unsafe` `ptrEq`:** hash-consing assigns
  identical `LevelId` / `ExprId` (`UInt32`) to structurally equal terms, so
  `isDefEq` and memo lookups compare 32-bit integers instead of walking DAGs.
* **O(1) cached metadata (`metaW : UInt64`):** packs `bvarBound` (20 bits),
  `fvarBound` (20 bits), `hasLP` (1 bit), `hasLet` (1 bit), `hasLetProj` (1 bit),
  and `pwCode` (16 bits) into one `< 2^63` word — eliminating `exprMetaFO`'s
  exponential tree walks.
* **Shared read-only / thread-local overlay split (`DualArena`):**
  - `EnvX` holds all global constants + their `LevelArena` / `ExprArena`
    (`0 ..< env.exprs.size`), built once in Phase A and immortalized
    (`rc := 0x80000000` + `mprotect(PROT_READ)`) by the C harness.
  - Each Phase B pthread worker holds a private `LocalArena` whose fresh IDs start
    at `env.exprs.size` — zero writes to `EnvX`, zero atomics, zero copying!
* **Arbitrary-precision `Nat` literals:** stored in `natPool : Array Nat`, lowered
  via `--nat-cells` (`IxCC.BigNat`) for exact `Nat ≥ 2^63` arithmetic.
-/

set_option autoImplicit false

namespace Ix.Experimental.X86

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

abbrev LevelId := UInt32
abbrev ExprId  := UInt32
abbrev ConstId := UInt32

/-! ## Well-known pinned role `ConstId` slots (indices `0..31`)

Dense slots `0..31` are reserved for pinned kernel roles so hot-path checks
(`Nat`, `Nat.zero`, `Nat.succ`, `Nat.add`, `Eq`, `False`, `PUnit`, `Quot`, ...)
are single `UInt32` comparisons with zero hash-table or trie lookups. User
declarations occupy `ConstId ≥ 32`. -/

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

/-! ## Level Arena -/

/-- Level constructor tags. -/
def ltagZero  : UInt8 := 0
def ltagSucc  : UInt8 := 1
def ltagMax   : UInt8 := 2
def ltagIMax  : UInt8 := 3
def ltagParam : UInt8 := 4

def lflagHasParam   : UInt8 := 1
def lflagAlwaysZero : UInt8 := 2
def lflagNeverZero  : UInt8 := 4

@[inline] def packLvlFlags (hp az nz : Bool) : UInt8 :=
  (if hp then lflagHasParam else 0) |||
  (if az then lflagAlwaysZero else 0) |||
  (if nz then lflagNeverZero else 0)

/-- Structure-of-Arrays hash-consed universe level arena.
Index `0` is always `.zero` when initialized via `LevelArena.empty`.
`hasParam` stores packed 3-bit flags (`hasParam | alwaysZero | neverZero`) for O(1) queries. -/
structure LevelArena where
  tags     : Array UInt8
  arg0     : Array UInt32
  arg1     : Array UInt32
  hasParam : Array UInt8
  hc       : Map64
  deriving Inhabited

namespace LevelArena

def empty (cap : Nat := 32) : LevelArena :=
  let c := if Nat.blt cap 8 then 8 else cap
  let tags := (emptyU8 c).push ltagZero
  let arg0 := (emptyU32 c).push (0 : UInt32)
  let arg1 := (emptyU32 c).push (0 : UInt32)
  let hasParam := (emptyU8 c).push lflagAlwaysZero
  let hc := (Map64.empty 64).insert (packTagPair32 ltagZero 0 0) 0
  { tags, arg0, arg1, hasParam, hc }

@[inline] def size (a : LevelArena) : Nat := a.tags.size
@[inline] def tagAt (a : LevelArena) (i : Nat) : UInt8 := a.tags.getD i ltagZero
@[inline] def arg0At (a : LevelArena) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At (a : LevelArena) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def flagsAt (a : LevelArena) (i : Nat) : UInt8 := a.hasParam.getD i 0
@[inline] def hasParamAt (a : LevelArena) (i : Nat) : Bool :=
  (a.hasParam.getD i 0 &&& lflagHasParam) != 0
@[inline] def isAlwaysZeroAt (a : LevelArena) (i : Nat) : Bool :=
  (a.hasParam.getD i 0 &&& lflagAlwaysZero) != 0
@[inline] def isNeverZeroAt (a : LevelArena) (i : Nat) : Bool :=
  (a.hasParam.getD i 0 &&& lflagNeverZero) != 0

@[inline] def fitsU31Idx (n : Nat) : Bool :=
  Nat.blt n 0x80000000

@[inline] def isExactTagPair (tag : UInt8) (a0 a1 : UInt32) : Bool :=
  (((a0 ||| a1) &&& (0xE0000000 : UInt32)) == (0 : UInt32)) &&
  ((tag &&& (0xF0 : UInt8)) == (0 : UInt8))

def internRaw (a : LevelArena) (base : Nat) (tag : UInt8) (x y : UInt32) (flags : UInt8) :
    LevelArena × LevelId :=
  let tag := tag ||| (0 : UInt8)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let flags := flags ||| (0 : UInt8)
  if isExactTagPair tag x y then
    let key := packTagPair32 tag x y
    let hit := a.hc.getRaw key
    if hit != notFound32 && Nat.ble base hit.toNat &&
        a.tagAt (hit.toNat - base) == tag &&
        a.arg0At (hit.toNat - base) == x &&
        a.arg1At (hit.toNat - base) == y then (a, hit)
    else
      let idNat := base + a.tags.size
      if !fitsU31Idx idNat then (a, notFound32)
      else
        let ⟨tags, arg0, arg1, hasParam, hc⟩ := a
        let id := UInt32.ofNat idNat
        let hc' := if hit == notFound32 then hc.insert key id else hc
        let a' : LevelArena :=
          { tags := tags.push tag
            arg0 := arg0.push x
            arg1 := arg1.push y
            hasParam := hasParam.push flags
            hc := hc' }
        (a', id)
  else
    let idNat := base + a.tags.size
    if !fitsU31Idx idNat then (a, notFound32)
    else
      let ⟨tags, arg0, arg1, hasParam, hc⟩ := a
      let id := UInt32.ofNat idNat
      let a' : LevelArena :=
        { tags := tags.push tag
          arg0 := arg0.push x
          arg1 := arg1.push y
          hasParam := hasParam.push flags
          hc }
      (a', id)

end LevelArena

/-- Isolated Phase-A `EnvX` universe level arena backed by `EnvMap64` (`Array Nat` gives
`allBoxed = true` at the export boundary so `EnvX` never triggers `FLOW_BAD` into thread-local
packed `LevelArena`/`ExprArena`/`Map32`/`Map64`). -/
structure EnvLevelArena where
  tags     : Array Nat
  arg0     : Array Nat
  arg1     : Array Nat
  hasParam : Array Nat
  hc       : EnvMap64
  isEnv    : Bool := true
  deriving Inhabited

namespace EnvLevelArena

def empty (cap : Nat := 32) : EnvLevelArena :=
  let c := if Nat.blt cap 8 then 8 else cap
  let tags := (envEmptyNat c c).push ltagZero.toNat
  let arg0 := (envEmptyNat c c).push 0
  let arg1 := (envEmptyNat c c).push 0
  let hasParam := (envEmptyNat c c).push lflagAlwaysZero.toNat
  let hc := (EnvMap64.empty 64).insert (packTagPair32 ltagZero 0 0) 0
  { tags, arg0, arg1, hasParam, hc, isEnv := true }

@[inline] def size (a : EnvLevelArena) : Nat := a.tags.size
@[inline] def tagAt (a : EnvLevelArena) (i : Nat) : UInt8 :=
  UInt8.ofNat (a.tags.getD i ltagZero.toNat)
@[inline] def arg0At (a : EnvLevelArena) (i : Nat) : UInt32 :=
  UInt32.ofNat (a.arg0.getD i 0)
@[inline] def arg1At (a : EnvLevelArena) (i : Nat) : UInt32 :=
  UInt32.ofNat (a.arg1.getD i 0)
@[inline] def flagsAt (a : EnvLevelArena) (i : Nat) : UInt8 :=
  UInt8.ofNat (a.hasParam.getD i 0)
@[inline] def hasParamAt (a : EnvLevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagHasParam) != 0
@[inline] def isAlwaysZeroAt (a : EnvLevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagAlwaysZero) != 0
@[inline] def isNeverZeroAt (a : EnvLevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagNeverZero) != 0

def internRaw (a : EnvLevelArena) (base : Nat) (tag : UInt8) (x y : UInt32) (flags : UInt8) :
    EnvLevelArena × LevelId :=
  if LevelArena.isExactTagPair tag x y then
    let key := packTagPair32 tag x y
    let hit := a.hc.getRaw key
    if hit != notFound32 && Nat.ble base hit.toNat &&
        a.tagAt (hit.toNat - base) == tag &&
        a.arg0At (hit.toNat - base) == x &&
        a.arg1At (hit.toNat - base) == y then (a, hit)
    else
      let idNat := base + a.tags.size
      if !LevelArena.fitsU31Idx idNat then (a, notFound32)
      else
        let ⟨tags, arg0, arg1, hasParam, hc, _⟩ := a
        let id := UInt32.ofNat idNat
        let hc' := if hit == notFound32 then hc.insert key id else hc
        let a' : EnvLevelArena :=
          { tags := tags.push tag.toNat
            arg0 := arg0.push x.toNat
            arg1 := arg1.push y.toNat
            hasParam := hasParam.push flags.toNat
            hc := hc'
            isEnv := true }
        (a', id)
  else
    let idNat := base + a.tags.size
    if !LevelArena.fitsU31Idx idNat then (a, notFound32)
    else
      let ⟨tags, arg0, arg1, hasParam, hc, _⟩ := a
      let id := UInt32.ofNat idNat
      let a' : EnvLevelArena :=
        { tags := tags.push tag.toNat
          arg0 := arg0.push x.toNat
          arg1 := arg1.push y.toNat
          hasParam := hasParam.push flags.toNat
          hc
          isEnv := true }
      (a', id)

end EnvLevelArena

/-! ## Flat `LevelId` Slice Pool (`LvlPool`)

Constant applications `.const cid [u₀, ..., uₖ₋₁]` with `k ≥ 2` reference a slice
`(start, len)` packed into one `UInt32` (`start` in low 26 bits = 67M entries,
`len` in top 6 bits = up to 63 universe parameters) inside a flat `Array UInt32`.
Single-level constants (`k = 1`) use `etagConst1` directly with zero slice pool
overhead and full hash-consing! -/

@[inline] def packSlice (start len : Nat) : UInt32 :=
  if Nat.blt start 0x03FFFFFF && Nat.blt len 64 then
    ((UInt32.ofNat len) <<< (26 : UInt32)) ||| (UInt32.ofNat start)
  else notFound32

@[inline] def sliceStart (p : UInt32) : Nat := (p &&& (0x03FFFFFF : UInt32)).toNat
@[inline] def sliceLen   (p : UInt32) : Nat := (p >>> (26 : UInt32)).toNat

/-! ## Packed `Expr` Metadata Word (`metaW : UInt64`, strictly `< 2^63`)

Bit layout (all 62 bits used, bit 63 always 0):
* bits `0..19`  (20b): `bvarBound` (clamped to `0xFFFFF`)
* bits `20..39` (20b): `fvarBound` (clamped to `0xFFFFF`)
* bit  `40`     (1b):  `hasLP`
* bit  `41`     (1b):  `hasLet`
* bit  `42`     (1b):  `hasLetProj`
* bits `43..58` (16b): `pwCode` (`0 = never`, `1 = always`, `2+ = param mask`)
-/

def boundClamp : Nat := 0xFFFFF

@[inline] def clamp20 (n : Nat) : UInt64 :=
  UInt64.ofNat (if Nat.ble boundClamp n then boundClamp else n)

/-- Sticky decrement for saturated 20-bit bounds: `0xFFFFF` never decays under binders. -/
@[inline] def decBound20 (b : Nat) : Nat :=
  if Nat.ble boundClamp b then boundClamp else b - 1

def metaFlagLP      : UInt64 := (1 : UInt64) <<< (40 : UInt64)
def metaFlagLetProj : UInt64 := (1 : UInt64) <<< (42 : UInt64)
def metaFlagLetBoth : UInt64 := (3 : UInt64) <<< (41 : UInt64)
def metaFlagMask    : UInt64 := (7 : UInt64) <<< (40 : UInt64)

@[inline] def packMetaFlags (bv fv : Nat) (flags : UInt64) : UInt64 :=
  clamp20 bv ||| (clamp20 fv <<< (20 : UInt64)) ||| flags

@[inline] def packMeta (bv fv : Nat) (hasLP hasLet hasLetProj : Bool) (pwCode : UInt32) : UInt64 :=
  let w0 := clamp20 bv
  let w1 := clamp20 fv <<< (20 : UInt64)
  let w2 := if hasLP then metaFlagLP else 0
  let w3 := if hasLet then ((1 : UInt64) <<< (41 : UInt64)) else 0
  let w4 := if hasLetProj then metaFlagLetProj else 0
  let w5 := (pwCode.toUInt64 &&& (0xFFFF : UInt64)) <<< (43 : UInt64)
  w0 ||| w1 ||| w2 ||| w3 ||| w4 ||| w5

@[inline] def metaBVarBound (w : UInt64) : Nat :=
  ((w &&& (0xFFFFF : UInt64)).toUInt32).toNat

@[inline] def metaFVarBound (w : UInt64) : Nat :=
  (((w >>> (20 : UInt64)) &&& (0xFFFFF : UInt64)).toUInt32).toNat

@[inline] def metaHasLP (w : UInt64) : Bool :=
  ((w >>> (40 : UInt64)) &&& (1 : UInt64)) != 0

@[inline] def metaHasLet (w : UInt64) : Bool :=
  ((w >>> (41 : UInt64)) &&& (1 : UInt64)) != 0

@[inline] def metaHasLetProj (w : UInt64) : Bool :=
  ((w >>> (42 : UInt64)) &&& (1 : UInt64)) != 0

@[inline] def metaPwCode (w : UInt64) : UInt32 :=
  ((w >>> (43 : UInt64)) &&& (0xFFFF : UInt64)).toUInt32

@[inline] def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

/-! ## Expression Arena (`ExprArena`) -/

/-- Expression constructor tags. -/
def etagBVar    : UInt8 := 0
def etagFVar    : UInt8 := 1
def etagSort    : UInt8 := 2
def etagConst   : UInt8 := 3
def etagApp     : UInt8 := 4
def etagLam     : UInt8 := 5
def etagForallE : UInt8 := 6
def etagLetE    : UInt8 := 7
def etagNatLit  : UInt8 := 8
def etagStrLit  : UInt8 := 9
def etagProj    : UInt8 := 10
def etagConst1  : UInt8 := 11

def maskConstTag       : UInt32 := ((1 : UInt32) <<< (3 : UInt32)) ||| ((1 : UInt32) <<< (11 : UInt32))
def maskBinderTag      : UInt32 := ((1 : UInt32) <<< (5 : UInt32)) ||| ((1 : UInt32) <<< (6 : UInt32))
def maskBinderOrLetTag : UInt32 := maskBinderTag ||| ((1 : UInt32) <<< (7 : UInt32))
def maskWhnfCoreTag    : UInt32 := ((1 : UInt32) <<< (4 : UInt32)) ||| ((1 : UInt32) <<< (7 : UInt32)) ||| ((1 : UInt32) <<< (10 : UInt32))
def maskWhnfHeadTag    : UInt32 := ((1 : UInt32) <<< (5 : UInt32)) ||| ((1 : UInt32) <<< (7 : UInt32)) ||| ((1 : UInt32) <<< (10 : UInt32))
def maskWhnfAppTag     : UInt32 := maskWhnfHeadTag ||| maskConstTag
def maskWhnfAuxTag     : UInt32 := maskWhnfCoreTag ||| maskConstTag
def maskNoValKind      : UInt32 := ((1 : UInt32) <<< (1 : UInt32)) ||| ((1 : UInt32) <<< (5 : UInt32)) ||| ((1 : UInt32) <<< (6 : UInt32)) ||| ((1 : UInt32) <<< (7 : UInt32))
def maskValKind        : UInt32 := ((1 : UInt32) <<< (2 : UInt32)) ||| ((1 : UInt32) <<< (3 : UInt32)) ||| ((1 : UInt32) <<< (4 : UInt32))

@[inline] def tagInMask (t : UInt8) (m : UInt32) : Bool :=
  (((1 : UInt32) <<< t.toUInt32) &&& m) != 0

@[inline] def isConstTag (t : UInt8) : Bool :=
  tagInMask t maskConstTag

@[inline] def isBinderTag (t : UInt8) : Bool :=
  tagInMask t maskBinderTag

/-- Thread-local Structure-of-Arrays hash-consed expression DAG arena (`locExprs`).
All hot arrays are packed `.w8` / `.w32` / `.w64` (`scan = 0`, O(1) free), strictly isolated
from export-parameter `EnvX` (`EnvMap64` / `EnvLevelArena` / `PagedExprArena`). -/
structure ExprArena where
  tags      : Array UInt8
  arg0      : Array UInt32
  arg1      : Array UInt32
  metaLo    : Array UInt32
  metaHi    : Array UInt32
  lvlSlices : Array UInt32
  extra0    : Array UInt32   -- letE val / proj fieldIdx
  extra1    : Array UInt32   -- letE body / proj expr
  natPool   : Array Nat
  strOff    : Array UInt32   -- packed (start, len) into strBytes
  strBytes  : Array UInt8
  hc        : Map64
  deriving Inhabited

namespace ExprArena

def empty (cap : Nat := 128) : ExprArena :=
  let c := if Nat.blt cap 16 then 16 else cap
  { tags      := emptyU8 c
    arg0      := emptyU32 c
    arg1      := emptyU32 c
    metaLo    := emptyU32 c
    metaHi    := emptyU32 c
    lvlSlices := emptyU32 64
    extra0    := emptyU32 16
    extra1    := emptyU32 16
    natPool   := emptyNat 16 c
    strOff    := emptyU32 8
    strBytes  := emptyU8 32
    hc        := Map64.empty (c * 2) }

@[inline] def size (a : ExprArena) : Nat := a.tags.size
@[inline] def tagAt (a : ExprArena) (i : Nat) : UInt8 := a.tags.getD i etagBVar
@[inline] def arg0At (a : ExprArena) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At (a : ExprArena) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def metaAt (a : ExprArena) (i : Nat) : UInt64 :=
  ((a.metaHi.getD i 0).toUInt64 <<< (32 : UInt64)) ||| (a.metaLo.getD i 0).toUInt64

end ExprArena

/-! ## Global Environment (`EnvX`) & Constant Entries -/

/-- Constant kind codes (packed `UInt8`). -/
def ckindEmpty  : UInt8 := 0
def ckindAxiom  : UInt8 := 1
def ckindDefn   : UInt8 := 2
def ckindThm    : UInt8 := 3
def ckindOpaque : UInt8 := 4
def ckindInd    : UInt8 := 5
def ckindCtor   : UInt8 := 6
def ckindRec    : UInt8 := 7

/-- Reducibility hint tags (matching `Ix.Kernel.ReducibilityHint`). -/
def hintOpaque  : UInt8 := 0
def hintAbbrev  : UInt8 := 1
def hintRegular : UInt8 := 2

/-- One iota recursor rule stored in `EnvX`. -/
structure RecRuleX where
  ctorCid    : ConstId
  ctorParams : UInt32 := 0
  nfields    : UInt32
  rhs        : ExprId
  isK        : Bool := false
  isEta      : Bool := false
  deriving Inhabited

/-- Projection table metadata for a single-constructor structure (`fieldTypes : Array Nat`
keeps `ProjEntryX` `allBoxed = true` inside `EnvX.consts : Array ConstEntry`). -/
structure ProjEntryX where
  structCid  : ConstId
  ctorCid    : ConstId
  numParams  : UInt32
  numFields  : UInt32
  structSort : LevelId := notFound32
  fieldTypes : Array Nat
  deriving Inhabited

/-- Bitflags for `ConstEntry.propFlags` (sound O(1) proof-irrel & type-sort filters). -/
def pflagNeverProp      : UInt8 := 1 -- term headed by `ce` (any arity) is NEVER a proof
def pflagTypeNeverZero  : UInt8 := 2 -- `ce` is a type former returning `Sort u` with `neverZero u`
def pflagAlwaysProp     : UInt8 := 4 -- term headed by `ce` (any arity) is ALWAYS a proof
def pflagTypeAlwaysZero : UInt8 := 8 -- `ce` is a type former returning `Sort u` with `alwaysZero u`

/-- Dense constant entry stored at `EnvX.consts[cid]`. -/
structure ConstEntry where
  kind       : UInt8
  numLvls    : UInt32
  typeId     : ExprId
  valueId    : ExprId        -- defn / thm / opaque value (or 0)
  hintKind   : UInt8         -- hintOpaque / hintAbbrev / hintRegular
  hintHeight : UInt32        -- height when hintRegular
  numParams  : UInt32        -- ind / ctor / rec
  numFields  : UInt32        -- ctor nFields / rec majorIdx / ind etaFields
  rulePrefix : UInt32        -- rec rulePrefix
  isK        : Bool          -- rec/ind K-like
  isEta      : Bool := false -- ind structure-eta capable
  isUnitLike : Bool := false -- ind unit-like (single 0-field ctor, 0 indices)
  propFlags  : UInt8 := 0    -- packed `pflag*` O(1) proof-irrel / type-sort bits
  typeArity  : UInt32 := notFound32 -- exact syntactic ∀-arity for `pflagType*` checks
  etaCtor    : ConstId := 0  -- ind single constructor (or ctor parentInd for ckindCtor)
  resSort    : LevelId := 0  -- ind result sort level (for capsNeverZero)
  rules      : Array RecRuleX
  proj       : Option ProjEntryX
  deriving Inhabited

@[inline] def emptyRecRules (cap : Nat) : Array RecRuleX :=
  ((Array.emptyWithCapacity (cap + 6)).push { ctorCid := 0, nfields := 0, rhs := 0 }).pop

def emptyConstEntry : ConstEntry :=
  { kind := ckindEmpty, numLvls := 0, typeId := 0, valueId := 0
    hintKind := hintOpaque, hintHeight := 0, numParams := 0, numFields := 0
    rulePrefix := 0, isK := false, isEta := false, isUnitLike := false
    propFlags := 0, typeArity := notFound32, etaCtor := 0, resSort := 0
    rules := emptyRecRules 0, proj := none }

@[inline] def emptyLvlArr : Array LevelId := emptyU32 0

@[inline] def singletonLvlArr (u : LevelId) : Array LevelId :=
  (emptyU32 1).push (u ||| (0 : UInt32))

/-! ## Paged Phase-A Expression Arena (`ExprPage`, `PagedExprArena`)

Splits the global Phase-A expression table across fixed `2^22`-entry (`4,194,304`)
pages so every single heap cell stays `≤ 32 MiB` (`16×` below `IxCC`'s `512 MiB`
single-cell cap even when boxed as an export parameter on full Mathlib's `101M+`
expressions!) while keeping ANF node count tiny (~5 nodes per lookup). -/

def exprPageShift : UInt32 := 22
def exprPageSize  : Nat    := 4194304 -- 2^22 (<= 32 MiB per boxed array!)
def exprPageMask  : UInt32 := 0x3FFFFF

structure ExprPage where
  tags   : Array Nat
  arg0   : Array Nat
  arg1   : Array Nat
  metaLo : Array Nat
  metaHi : Array Nat
  deriving Inhabited

namespace ExprPage

def empty (cap : Nat := 256) : ExprPage :=
  { tags   := envEmptyNat cap cap
    arg0   := envEmptyNat cap cap
    arg1   := envEmptyNat cap cap
    metaLo := envEmptyNat cap cap
    metaHi := envEmptyNat cap cap }

@[inline] def pushNode (pg : ExprPage) (tag : UInt8) (a0 a1 mLo mHi : UInt32) : ExprPage :=
  let ⟨tags, arg0, arg1, metaLo, metaHi⟩ := pg
  ⟨tags.push tag.toNat, arg0.push a0.toNat, arg1.push a1.toNat,
   metaLo.push mLo.toNat, metaHi.push mHi.toNat⟩

end ExprPage

structure PagedExprArena where
  pages     : Array ExprPage
  emptyPg   : ExprPage
  totalSize : UInt32
  lvlSlices : Array Nat
  extra0    : Array Nat
  extra1    : Array Nat
  natPool   : Array Nat
  strOff    : Array Nat
  strBytes  : Array Nat
  deriving Inhabited

namespace PagedExprArena

def empty (cap : Nat := 256) : PagedExprArena :=
  { pages     := (Array.emptyWithCapacity 35).push (ExprPage.empty cap)
    emptyPg   := ExprPage.empty 0
    totalSize := (0 : UInt32)
    lvlSlices := envEmptyNat 64 cap
    extra0    := envEmptyNat 32 cap
    extra1    := envEmptyNat 32 cap
    natPool   := envEmptyNat 17 cap
    strOff    := envEmptyNat 16 cap
    strBytes  := envEmptyNat 65 cap }

@[inline] def size (a : PagedExprArena) : Nat := a.totalSize.toNat
@[inline] def pageOf (a : PagedExprArena) (e : ExprId) : ExprPage :=
  a.pages.getD (e >>> exprPageShift).toNat a.emptyPg
@[inline] def offOf (e : ExprId) : Nat := (e &&& exprPageMask).toNat
@[inline] def tagAt (a : PagedExprArena) (e : ExprId) : UInt8 :=
  UInt8.ofNat ((a.pageOf e).tags.getD (offOf e) etagBVar.toNat)
@[inline] def arg0At (a : PagedExprArena) (e : ExprId) : UInt32 :=
  UInt32.ofNat ((a.pageOf e).arg0.getD (offOf e) 0)
@[inline] def arg1At (a : PagedExprArena) (e : ExprId) : UInt32 :=
  UInt32.ofNat ((a.pageOf e).arg1.getD (offOf e) 0)
@[inline] def metaLoAt (a : PagedExprArena) (e : ExprId) : UInt32 :=
  UInt32.ofNat ((a.pageOf e).metaLo.getD (offOf e) 0)
@[inline] def metaHiAt (a : PagedExprArena) (e : ExprId) : UInt32 :=
  UInt32.ofNat ((a.pageOf e).metaHi.getD (offOf e) 0)
@[inline] def metaAt (a : PagedExprArena) (e : ExprId) : UInt64 :=
  let pg := a.pageOf e
  let o := offOf e
  (UInt32.ofNat (pg.metaLo.getD o 0)).toUInt64 ||| ((UInt32.ofNat (pg.metaHi.getD o 0)).toUInt64 <<< (32 : UInt64))

def pushNode (ea : PagedExprArena) (tag : UInt8) (a0 a1 mLo mHi : UInt32) :
    PagedExprArena × ExprId :=
  if !LevelArena.fitsU31Idx (ea.totalSize.toNat + 1) then (ea, notFound32)
  else
    let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
    let id := totalSize
    let lastIdx := pages.size - 1
    let pg := pages.getD lastIdx emptyPg
    if Nat.blt 0 pages.size && Nat.blt pg.tags.size exprPageSize then
      let cleared := pages.setIfInBounds lastIdx emptyPg
      let pg' := pg.pushNode tag a0 a1 mLo mHi
      (⟨cleared.setIfInBounds lastIdx pg', emptyPg, totalSize + (1 : UInt32), lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩, id)
    else
      let pgNew := (ExprPage.empty 1024).pushNode tag a0 a1 mLo mHi
      (⟨pages.push pgNew, emptyPg, totalSize + (1 : UInt32), lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩, id)

end PagedExprArena

/-- Shared read-only global environment built in Phase A, then immortalized
(`rc := 0x80000000` + `mprotect(PROT_READ)`) before Phase B pthread checking. -/
structure EnvX where
  levels    : EnvLevelArena
  exprs     : PagedExprArena
  envHc     : ShardedMap64
  consts    : Array ConstEntry
  hasNat    : Bool
  hasNatOps : Bool
  hasStr    : Bool
  hasPUnit  : Bool
  hasEq     : Bool
  hasQuot   : Bool
  hasAnd    : Bool := false
  deriving Inhabited

def mkEmptyConstsLoop : Nat → Array ConstEntry → Array ConstEntry
  | 0, acc => acc
  | n + 1, acc => mkEmptyConstsLoop n (acc.push emptyConstEntry)

def EnvX.empty (capHint : Nat := 128) : EnvX :=
  let c := if Nat.blt capHint cidFirstUser.toNat then cidFirstUser.toNat else capHint
  { levels    := EnvLevelArena.empty 64
    exprs     := PagedExprArena.empty 256
    envHc     := ShardedMap64.empty 64
    consts    := mkEmptyConstsLoop c (Array.emptyWithCapacity (c + 31))
    hasNat    := false
    hasNatOps := false
    hasStr    := false
    hasPUnit  := false
    hasEq     := false
    hasQuot   := false
    hasAnd    := false }

def peelEnvForallCountLoop (ea : PagedExprArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if ea.tagAt e == etagForallE then peelEnvForallCountLoop ea fuel (ea.arg1At e) (n + 1)
    else (e, n)

def getEnvAppFnCountLoop (ea : PagedExprArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if ea.tagAt e == etagApp then getEnvAppFnCountLoop ea fuel (ea.arg0At e) (n + 1)
    else (e, n)

@[inline] def envConstNumLvls (ea : PagedExprArena) (e : ExprId) : Nat :=
  let t := ea.tagAt e
  if t == etagConst1 then 1
  else if t == etagConst then sliceLen (ea.arg1At e)
  else 0

def computePropFlagsApp (ea : PagedExprArena) (cs : Array ConstEntry) (body : ExprId) :
    Nat → UInt8 × UInt32
  | 0 => (0, notFound32)
  | k + 1 =>
    if k != 0 then computePropFlagsApp ea cs body k
    else
      let (h, nArgs) := getEnvAppFnCountLoop ea 256 body 0
      let ht := ea.tagAt h
      if isConstTag ht then
        let hcid := (ea.arg0At h).toNat
        if Nat.blt hcid cs.size then
          let hce := cs.getD hcid emptyConstEntry
          if hce.typeArity != notFound32 then
            if nArgs == hce.typeArity.toNat then
              let okLvls :=
                if ht == etagConst1 then hce.numLvls == (1 : UInt32)
                else sliceLen (ea.arg1At h) == hce.numLvls.toNat
              if okLvls then
                if (hce.propFlags &&& pflagTypeAlwaysZero) != 0 then
                  (pflagAlwaysProp, notFound32)
                else if (hce.propFlags &&& pflagTypeNeverZero) != 0 then
                  (pflagNeverProp, notFound32)
                else (0, notFound32)
              else (0, notFound32)
            else (0, notFound32)
          else (0, notFound32)
        else (0, notFound32)
      else (0, notFound32)

/-- Sound O(1) Phase-A proof-irrelevance & type-sort classification (`pflagNeverProp`,
`pflagTypeNeverZero`, `pflagAlwaysProp`, `pflagTypeAlwaysZero`) + exact syntactic
`typeArity` for `Sort`-returning type formers. -/
def computePropFlags (levels : EnvLevelArena) (ea : PagedExprArena) (cs : Array ConstEntry)
    (ce : ConstEntry) : UInt8 × UInt32 :=
  if ce.kind == ckindEmpty then (0, notFound32)
  else if ce.kind == ckindThm then (pflagAlwaysProp, notFound32)
  else
    let (body, numPis) := peelEnvForallCountLoop ea 256 ce.typeId 0
    if ea.tagAt body == etagSort then
      let u := (ea.arg0At body).toNat
      let ar := if LevelArena.fitsU31Idx numPis then UInt32.ofNat numPis else notFound32
      if levels.isAlwaysZeroAt u then
        (pflagNeverProp ||| pflagTypeAlwaysZero, ar)
      else if levels.isNeverZeroAt u then
        (pflagNeverProp ||| pflagTypeNeverZero, ar)
      else
        (pflagNeverProp, ar)
    else if ce.kind == ckindInd then
      if levels.isNeverZeroAt ce.resSort.toNat then
        (pflagNeverProp ||| pflagTypeNeverZero, notFound32)
      else (pflagNeverProp, notFound32)
    else computePropFlagsApp ea cs body 1

/-- Extend `env.consts` if `cid ≥ env.consts.size` and write `ce` at `cid` (linear in-place). -/
def EnvX.setConst (env : EnvX) (cid : ConstId) (ce : ConstEntry) : EnvX :=
  let ⟨levels, exprs, envHc, cs0, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
  let (pf, tar) := computePropFlags levels exprs cs0 ce
  let ce' := { ce with propFlags := ce.propFlags ||| pf, typeArity := tar }
  let idx := cid.toNat
  let cs :=
    if Nat.blt idx cs0.size then
      cs0.setIfInBounds idx ce'
    else
      let need := idx + 1 - cs0.size
      let grown := mkEmptyConstsLoop need cs0
      grown.setIfInBounds idx ce'
  let hasNat' := hasNat || cid == cidNatSucc
  let hasNatOps' := hasNatOps || (Nat.ble cidNatPred.toNat idx && Nat.ble idx cidNatShiftRight.toNat)
  let hasStr' := hasStr || cid == cidString || cid == cidStringOfList
  let hasPUnit' := hasPUnit || cid == cidPUnitRec
  let hasEq' := hasEq || cid == cidEqRec
  let hasQuot' := hasQuot || cid == cidQuotLift
  let hasAnd' := hasAnd || cid == cidAnd
  ⟨levels, exprs, envHc, cs, hasNat', hasNatOps', hasStr', hasPUnit', hasEq', hasQuot', hasAnd'⟩

@[inline] def EnvX.find? (env : EnvX) (cid : ConstId) : Option ConstEntry :=
  let idx := cid.toNat
  if Nat.blt idx env.consts.size then
    let ce := env.consts.getD idx emptyConstEntry
    if ce.kind == ckindEmpty then none else some ce
  else none

/-! ## Dual-Region Overlay Arena (`DualArena`)

Zero-copy read-only access into immortalized `env` (`id < base`) + thread-local
allocation into `loc` (`id ≥ base`). Every Phase B worker starts with an empty
`LocalArena` and NEVER writes a single byte into `env`! -/

/-- Recursive shape-unification barrier: called with `0` on BOTH exported `env : EnvX`
(`.any` in `x86CheckBatch`) and locally built `mkBasisEnv` (`.data EnvX` in `x86SelfTest`),
unifying their shape to `.any` so `DualArena` & `CheckState` have ONE single `DynData`! -/
def hideEnvLoop : Nat → EnvX → EnvX
  | 0, e => e
  | k + 1, e => hideEnvLoop k e

/-- Two-constructor static `DataDecl` wrapper around read-only `EnvX` (both ctors have arity 1
and appear in `.case`, so `ShapeInfer` classifies `EnvBox` as a static `DataDecl` rather than a
`DynData`). That keeps `DualArena`'s `DynData` signature 100% invariant across all rounds and
exported roots (`any` in `x86CheckBatch` vs `mkBasisEnv` in `x86SelfTest`) without ever splitting
or demoting `locLevels`/`locExprs`/`Map32`/`Map64`! -/
inductive EnvBox where
  | mk (env : EnvX)
  | alt (env : EnvX)
  deriving Inhabited

def EnvBox.wrap (env : EnvX) : EnvBox :=
  if env.consts.size == 0x7FFFFFFF then .alt env else .mk env

def EnvBox.get : EnvBox → EnvX
  | .mk e => e
  | .alt e => e

structure DualArena where
  envBox     : EnvBox
  locLevels  : LevelArena
  locExprs   : ExprArena
  lvlBase32  : UInt32
  exprBase32 : UInt32
  deriving Inhabited

namespace DualArena

@[inline] def env (d : DualArena) : EnvX := d.envBox.get
@[inline] def envLevels (d : DualArena) : EnvLevelArena := d.envBox.get.levels
@[inline] def envExprs (d : DualArena) : PagedExprArena := d.envBox.get.exprs
@[inline] def envHc (d : DualArena) : ShardedMap64 := d.envBox.get.envHc

def ofEnv (env : EnvX) : DualArena :=
  { envBox     := EnvBox.wrap env
    locLevels  := { tags := emptyU8 32
                    arg0 := emptyU32 32
                    arg1 := emptyU32 32
                    hasParam := emptyU8 32
                    hc := Map64.empty 64 }
    locExprs   := ExprArena.empty 256
    lvlBase32  := if LevelArena.fitsU31Idx env.levels.size then (UInt32.ofNat env.levels.size) ||| (0 : UInt32) else notFound32
    exprBase32 := if LevelArena.fitsU31Idx env.exprs.size then (UInt32.ofNat env.exprs.size) ||| (0 : UInt32) else notFound32 }

@[inline] def lvlBase (d : DualArena) : Nat := d.lvlBase32.toNat
@[inline] def exprBase (d : DualArena) : Nat := d.exprBase32.toNat
@[inline] def lvlSliceBase (d : DualArena) : Nat := d.envExprs.lvlSlices.size
@[inline] def extraBase (d : DualArena) : Nat := d.envExprs.extra0.size
@[inline] def natBase (d : DualArena) : Nat := d.envExprs.natPool.size
@[inline] def strOffBase (d : DualArena) : Nat := d.envExprs.strOff.size
@[inline] def strBytesBase (d : DualArena) : Nat := d.envExprs.strBytes.size

@[inline] def lvlTag (d : DualArena) (u : LevelId) : UInt8 :=
  (if u32Lt u d.lvlBase32 then d.envLevels.tagAt u.toNat
   else d.locLevels.tagAt (u - d.lvlBase32).toNat) ||| (0 : UInt8)

@[inline] def lvlArg0 (d : DualArena) (u : LevelId) : UInt32 :=
  (if u32Lt u d.lvlBase32 then d.envLevels.arg0At u.toNat
   else d.locLevels.arg0At (u - d.lvlBase32).toNat) ||| (0 : UInt32)

@[inline] def lvlArg1 (d : DualArena) (u : LevelId) : UInt32 :=
  (if u32Lt u d.lvlBase32 then d.envLevels.arg1At u.toNat
   else d.locLevels.arg1At (u - d.lvlBase32).toNat) ||| (0 : UInt32)

@[inline] def lvlFlags (d : DualArena) (u : LevelId) : UInt8 :=
  (if u32Lt u d.lvlBase32 then d.envLevels.flagsAt u.toNat
   else d.locLevels.flagsAt (u - d.lvlBase32).toNat) ||| (0 : UInt8)

@[inline] def lvlHasParam (d : DualArena) (u : LevelId) : Bool :=
  (d.lvlFlags u &&& lflagHasParam) != 0

@[inline] def lvlIsAlwaysZero (d : DualArena) (u : LevelId) : Bool :=
  (d.lvlFlags u &&& lflagAlwaysZero) != 0

@[inline] def lvlIsNeverZero (d : DualArena) (u : LevelId) : Bool :=
  (d.lvlFlags u &&& lflagNeverZero) != 0

@[inline] def exprTag (d : DualArena) (e : ExprId) : UInt8 :=
  (if u32Lt e d.exprBase32 then d.envExprs.tagAt e
   else d.locExprs.tagAt (e - d.exprBase32).toNat) ||| (0 : UInt8)

@[inline] def exprArg0 (d : DualArena) (e : ExprId) : UInt32 :=
  (if u32Lt e d.exprBase32 then d.envExprs.arg0At e
   else d.locExprs.arg0At (e - d.exprBase32).toNat) ||| (0 : UInt32)

@[inline] def exprArg1 (d : DualArena) (e : ExprId) : UInt32 :=
  (if u32Lt e d.exprBase32 then d.envExprs.arg1At e
   else d.locExprs.arg1At (e - d.exprBase32).toNat) ||| (0 : UInt32)

@[inline] def exprMetaLo (d : DualArena) (e : ExprId) : UInt32 :=
  (if u32Lt e d.exprBase32 then d.envExprs.metaLoAt e
   else d.locExprs.metaLo.getD (e - d.exprBase32).toNat 0) ||| (0 : UInt32)

@[inline] def exprMetaHi (d : DualArena) (e : ExprId) : UInt32 :=
  (if u32Lt e d.exprBase32 then d.envExprs.metaHiAt e
   else d.locExprs.metaHi.getD (e - d.exprBase32).toNat 0) ||| (0 : UInt32)

@[inline] def exprMeta (d : DualArena) (e : ExprId) : UInt64 :=
  (if u32Lt e d.exprBase32 then d.envExprs.metaAt e
   else d.locExprs.metaAt (e - d.exprBase32).toNat) ||| (0 : UInt64)

@[inline] def exprBVarBound (d : DualArena) (e : ExprId) : Nat :=
  (d.exprMetaLo e &&& (0xFFFFF : UInt32)).toNat

@[inline] def exprHasLP (d : DualArena) (e : ExprId) : Bool :=
  (d.exprMetaHi e &&& (0x100 : UInt32)) != 0

@[inline] def exprHasLet (d : DualArena) (e : ExprId) : Bool :=
  (d.exprMetaHi e &&& (0x200 : UInt32)) != 0

@[inline] def exprHasLetProj (d : DualArena) (e : ExprId) : Bool :=
  (d.exprMetaHi e &&& (0x400 : UInt32)) != 0

@[inline] def exprPwCode (d : DualArena) (e : ExprId) : UInt32 :=
  (d.exprMetaHi e >>> (11 : UInt32)) &&& (0xFFFF : UInt32)

@[inline] def lvlSliceAt (d : DualArena) (idx : Nat) : LevelId :=
  let b := d.lvlSliceBase
  (if Nat.blt idx b then UInt32.ofNat (d.envExprs.lvlSlices.getD idx 0)
   else d.locExprs.lvlSlices.getD (idx - b) 0) ||| (0 : UInt32)

@[inline] def extra0At (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.extraBase
  (if Nat.blt idx b then UInt32.ofNat (d.envExprs.extra0.getD idx 0)
   else d.locExprs.extra0.getD (idx - b) 0) ||| (0 : UInt32)

@[inline] def extra1At (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.extraBase
  (if Nat.blt idx b then UInt32.ofNat (d.envExprs.extra1.getD idx 0)
   else d.locExprs.extra1.getD (idx - b) 0) ||| (0 : UInt32)

@[inline] def natAt (d : DualArena) (idx : Nat) : Nat :=
  let b := d.natBase
  if Nat.blt idx b then d.envExprs.natPool.getD idx 0
  else d.locExprs.natPool.getD (idx - b) 0

@[inline] def strOffAt (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.strOffBase
  (if Nat.blt idx b then UInt32.ofNat (d.envExprs.strOff.getD idx 0)
   else d.locExprs.strOff.getD (idx - b) 0) ||| (0 : UInt32)

@[inline] def strByteAt (d : DualArena) (idx : Nat) : UInt8 :=
  let b := d.strBytesBase
  (if Nat.blt idx b then UInt8.ofNat (d.envExprs.strBytes.getD idx 0)
   else d.locExprs.strBytes.getD (idx - b) 0) ||| (0 : UInt8)

def strBytesEqLoop (d : DualArena) (s1 s2 len : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble len i then true
    else if d.strByteAt (s1 + i) != d.strByteAt (s2 + i) then false
    else strBytesEqLoop d s1 s2 len rem (i + 1)

def strLitEq (d : DualArena) (e1 e2 : ExprId) : Bool :=
  let p1 := d.strOffAt (d.exprArg0 e1).toNat
  let p2 := d.strOffAt (d.exprArg0 e2).toNat
  let l1 := d.exprArg1 e1
  let l2 := d.exprArg1 e2
  if l1 != l2 then false
  else strBytesEqLoop d p1.toNat p2.toNat l1.toNat l1.toNat 0

def appendBytesLoop (src : Array UInt8) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | k + 1, i, acc =>
    if Nat.ble src.size i then acc
    else appendBytesLoop src k (i + 1) (acc.push ((src.getD i 0) ||| (0 : UInt8)))

/-- Tag `12` in hash-cons keys for multi-level `.const` (`us.size ≥ 2`, disjoint from `0..11`). -/
def hcTagConstMulti : UInt8 := 12

/-- Tag `13` in hash-cons keys for BigNat literals (`≥ 2^58`), strictly disjoint from small
`etagNatLit` (`< 2^58`, 1-to-1 bijection) so `2^128`/`2^256` can never collide with `nat(0)`! -/
def hcTagBigNat : UInt8 := 13

def natLitDirectBound : Nat := 288230376151711744 -- 2^58 (< 2^63)

def hashBigNatLoop : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, n, acc =>
    if n == 0 then acc
    else
      let limb := UInt64.ofNat n
      hashBigNatLoop k (n >>> 64) (mix58 acc limb)

def hashLvlArrLoop (us : Array LevelId) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, i, acc =>
    if Nat.ble us.size i then acc
    else hashLvlArrLoop us k (i + 1) (mix58 acc (us.getD i 0).toUInt64)

@[inline] def keyConstMulti (cid : ConstId) (us : Array LevelId) : UInt64 :=
  let h0 := mix58 cid.toUInt64 (UInt64.ofNat us.size)
  packTagHash58 hcTagConstMulti (hashLvlArrLoop us us.size 0 h0)

@[inline] def keyLetE (ty val body : ExprId) : UInt64 :=
  let h := ((ty.toUInt64 &&& (0x7FFFF : UInt64)) <<< (39 : UInt64)) |||
           ((val.toUInt64 &&& (0x7FFFF : UInt64)) <<< (20 : UInt64)) |||
           (body.toUInt64 &&& (0xFFFFF : UInt64))
  packTagHash58 etagLetE h

@[inline] def keyProj (scid fidx sub : UInt32) : UInt64 :=
  let h := ((scid.toUInt64 &&& (0xFFFFF : UInt64)) <<< (38 : UInt64)) |||
           ((fidx.toUInt64 &&& (0x3FF : UInt64)) <<< (28 : UInt64)) |||
           (sub.toUInt64 &&& (0xFFFFFFF : UInt64))
  packTagHash58 etagProj h

@[inline] def keyNatLit (n : Nat) : UInt64 :=
  if Nat.blt n natLitDirectBound then
    packTagHash58 etagNatLit (UInt64.ofNat n)
  else
    packTagHash58 hcTagBigNat (hashBigNatLoop 64 n (0x2545f4914f6cdd1d : UInt64))

def hashByteArrLoop (bs : Array UInt8) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, i, acc =>
    if Nat.ble bs.size i then acc
    else hashByteArrLoop bs k (i + 1) (mix58 acc (bs.getD i 0).toUInt64)

@[inline] def keyStrLit (bs : Array UInt8) : UInt64 :=
  packTagHash58 etagStrLit (hashByteArrLoop bs bs.size 0 (UInt64.ofNat bs.size))

def lvlSliceMatchesDualLoop (d : DualArena) (start : Nat) (us : Array LevelId) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    if Nat.ble us.size i then true
    else if d.lvlSliceAt (start + i) != us.getD i 0 then false
    else lvlSliceMatchesDualLoop d start us k (i + 1)

@[inline] def isConstMultiHit (d : DualArena) (id : ExprId) (cid : ConstId) (us : Array LevelId) : Bool :=
  if id == notFound32 then false
  else if d.exprTag id != etagConst || d.exprArg0 id != cid then false
  else
    let sl := d.exprArg1 id
    if sliceLen sl != us.size then false
    else lvlSliceMatchesDualLoop d (sliceStart sl) us us.size 0

@[inline] def isLetEHit (d : DualArena) (id ty val body : ExprId) : Bool :=
  if id == notFound32 then false
  else if d.exprTag id != etagLetE || d.exprArg0 id != ty then false
  else
    let ex := (d.exprArg1 id).toNat
    d.extra0At ex == val && d.extra1At ex == body

@[inline] def isProjHit (d : DualArena) (id : ExprId) (scid fidx sub : UInt32) : Bool :=
  if id == notFound32 then false
  else if d.exprTag id != etagProj || d.exprArg0 id != scid then false
  else
    let ex := (d.exprArg1 id).toNat
    d.extra0At ex == fidx && d.extra1At ex == sub

@[inline] def isNatLitHit (d : DualArena) (id : ExprId) (n : Nat) : Bool :=
  if id == notFound32 then false
  else if d.exprTag id != etagNatLit then false
  else Nat.beq (d.natAt (d.exprArg0 id).toNat) n

def strBytesMatchDualLoop (d : DualArena) (start : Nat) (bs : Array UInt8) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    if Nat.ble bs.size i then true
    else if d.strByteAt (start + i) != bs.getD i 0 then false
    else strBytesMatchDualLoop d start bs k (i + 1)

@[inline] def isStrLitHit (d : DualArena) (id : ExprId) (bs : Array UInt8) : Bool :=
  if id == notFound32 then false
  else if d.exprTag id != etagStrLit || (d.exprArg1 id).toNat != bs.size then false
  else
    let off := (d.strOffAt (d.exprArg0 id).toNat).toNat
    strBytesMatchDualLoop d off bs bs.size 0

/-- Intern a level in the thread-local overlay, checking read-only `envLevels.hc` first! -/
def mkLevel (d : DualArena) (tag : UInt8) (x y : UInt32) (flags : UInt8) : DualArena × LevelId :=
  let tag := tag ||| (0 : UInt8)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let flags := flags ||| (0 : UInt8)
  if LevelArena.isExactTagPair tag x y then
    let key := packTagPair32 tag x y
    let envHit := d.envLevels.hc.getRaw key
    if envHit != notFound32 &&
        d.envLevels.tagAt envHit.toNat == tag &&
        d.envLevels.arg0At envHit.toNat == x &&
        d.envLevels.arg1At envHit.toNat == y then (d, envHit)
    else
      let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
      let (loc', id) := locLevels.internRaw lvlBase32.toNat tag x y flags
      (⟨envBox, loc', locExprs, lvlBase32, exprBase32⟩, id)
  else
    let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
    let (loc', id) := locLevels.internRaw lvlBase32.toNat tag x y flags
    (⟨envBox, loc', locExprs, lvlBase32, exprBase32⟩, id)

@[inline] def mkLvlZero (d : DualArena) : DualArena × LevelId :=
  (d, 0)

@[inline] def mkLvlSucc (d : DualArena) (u : LevelId) : DualArena × LevelId :=
  d.mkLevel ltagSucc u 0 ((d.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero)

@[inline] def mkLvlParam (d : DualArena) (p : UInt32) : DualArena × LevelId :=
  d.mkLevel ltagParam p 0 lflagHasParam

/-- `combining` normalized `max`: pulls out common `succ`s and eliminates `zero`. -/
def mkLvlMaxCore : Nat → DualArena → LevelId → LevelId → DualArena × LevelId
  | 0, d, u, v =>
    let fu := d.lvlFlags u
    let fv := d.lvlFlags v
    let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
    d.mkLevel ltagMax u v fl
  | fuel + 1, d, u, v =>
    if u == v then (d, u)
    else
      let fu := d.lvlFlags u
      if (fu &&& lflagAlwaysZero) != 0 then (d, v)
      else
        let fv := d.lvlFlags v
        if (fv &&& lflagAlwaysZero) != 0 then (d, u)
        else if d.lvlTag u == ltagSucc && d.lvlTag v == ltagSucc then
          let (d1, m) := mkLvlMaxCore fuel d (d.lvlArg0 u) (d.lvlArg0 v)
          d1.mkLvlSucc m
        else
          let fl := (fu ||| fv) &&& (5 : UInt8)
          d.mkLevel ltagMax u v fl

@[inline] def mkLvlMax (d : DualArena) (u v : LevelId) : DualArena × LevelId :=
  mkLvlMaxCore (16 + (d.lvlBase + d.locLevels.size)) d u v

/-- `simplifyIMax`: eliminates `imax u 0 = 0`, `imax 0 v = v`, `imax 1 v = v`,
and `imax u v = max u v` whenever `v` is never zero. -/
def mkLvlIMax (d : DualArena) (u v : LevelId) : DualArena × LevelId :=
  let fv := d.lvlFlags v
  if (fv &&& lflagAlwaysZero) != 0 then (d, 0)
  else if (fv &&& lflagNeverZero) != 0 then d.mkLvlMax u v
  else
    let fu := d.lvlFlags u
    if (fu &&& lflagAlwaysZero) != 0 then (d, v)
    else if d.lvlTag u == ltagSucc && d.lvlIsAlwaysZero (d.lvlArg0 u) then (d, v)
    else if u == v then (d, u)
    else d.mkLevel ltagIMax u v ((fu ||| fv) &&& lflagHasParam)

/-- Push a level slice `[u₀, ..., uₖ₋₁]` into `locExprs.lvlSlices` (linear in-place). -/
def pushLvlSliceLoop (envLevels : EnvLevelArena) (locLevels : LevelArena) (lb32 : UInt32)
    (us : Array LevelId) : Nat → Nat → Array UInt32 → Bool → Array UInt32 × Bool
  | 0, _, acc, hp => (acc, hp)
  | fuel + 1, i, acc, hp =>
    if Nat.ble us.size i then (acc, hp)
    else
      let u := (us.getD i 0) ||| (0 : UInt32)
      let uHp := if u32Lt u lb32 then envLevels.hasParamAt u.toNat else locLevels.hasParamAt (u - lb32).toNat
      pushLvlSliceLoop envLevels locLevels lb32 us fuel (i + 1) (acc.push u) (hp || uHp)

def pushLvlSlice (d : DualArena) (us : Array LevelId) : DualArena × UInt32 × Bool :=
  if us.size == 0 then (d, 0, false)
  else
    let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
    let env := envBox.get
    let start := env.exprs.lvlSlices.size + locExprs.lvlSlices.size
    if !Nat.blt start 0x03FFFFFF || !Nat.blt us.size 64 || !Nat.blt (start + us.size) 0x04000000 then
      (⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩, notFound32, false)
    else
      let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
      let (sl', hp) := pushLvlSliceLoop env.levels locLevels lvlBase32 us us.size 0 lvlSlices false
      let le' : ExprArena := ⟨tags, arg0, arg1, metaLo, metaHi, sl', extra0, extra1, natPool, strOff, strBytes, hc⟩
      (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, packSlice start us.size, hp)

/-- Push a new 2-arg `Expr` node into thread-local `locExprs` and insert `(key, id)` into
`locExprs.hc` (linear in-place update; caller already verified exact key and missed `hc`). -/
def pushExprHCCore (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64)
    (key : UInt64) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushExprHCCore d tag a0 a1 mw key k
    else
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx idNat then (d, notFound32)
      else
        let tag := tag ||| (0 : UInt8)
        let a0 := a0 ||| (0 : UInt32)
        let a1 := a1 ||| (0 : UInt32)
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let id := UInt32.ofNat idNat
        let le' : ExprArena :=
          ⟨tags.push tag, arg0.push a0, arg1.push a1,
           metaLo.push mw.toUInt32, metaHi.push (mw >>> (32 : UInt64)).toUInt32,
           lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc.insert key id⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

@[inline] def pushExprHC (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64)
    (key : UInt64) : DualArena × ExprId :=
  d.pushExprHCCore tag a0 a1 mw key 1

/-- Push a new 2-arg `Expr` node without inserting into `hc` (used when `a0`/`a1 >= 2^29`
or `tag >= 16`, preserving the bijection invariant on `packTagPair32` keys in `hc`). -/
def pushExprNoHCCore (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) :
    Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushExprNoHCCore d tag a0 a1 mw k
    else
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx idNat then (d, notFound32)
      else
        let tag := tag ||| (0 : UInt8)
        let a0 := a0 ||| (0 : UInt32)
        let a1 := a1 ||| (0 : UInt32)
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let id := UInt32.ofNat idNat
        let le' : ExprArena :=
          ⟨tags.push tag, arg0.push a0, arg1.push a1,
           metaLo.push mw.toUInt32, metaHi.push (mw >>> (32 : UInt64)).toUInt32,
           lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

@[inline] def pushExprNoHC (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) :
    DualArena × ExprId :=
  d.pushExprNoHCCore tag a0 a1 mw 1

/-- Hash-cons a 2-arg `Expr` node: probes L1/L2-hot `locExprs.hc` first, then read-only `envHc`
only when `mayInEnv`. Non-exact inputs (`a0`/`a1 >= 2^29` or `tag >= 16`) bypass `hc` entirely. -/
def mkExprHC (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) :
    DualArena × ExprId :=
  let tag := tag ||| (0 : UInt8)
  let a0 := a0 ||| (0 : UInt32)
  let a1 := a1 ||| (0 : UInt32)
  let mw := mw ||| (0 : UInt64)
  if LevelArena.isExactTagPair tag a0 a1 then
    let key := packTagPair32 tag a0 a1
    let locHit := d.locExprs.hc.getRaw key
    if locHit != notFound32 then (d, locHit)
    else
      let mayInEnv :=
        if tag == etagFVar then false
        else if tag == etagApp || isBinderTag tag then
          u32Lt a0 d.exprBase32 && u32Lt a1 d.exprBase32
        else if tag == etagSort then u32Lt a0 d.lvlBase32
        else if tag == etagConst1 then u32Lt a1 d.lvlBase32
        else true
      let envHit := if mayInEnv then d.envHc.getRaw key else notFound32
      if envHit != notFound32 then (d, envHit)
      else d.pushExprHC tag a0 a1 mw key
  else d.pushExprNoHC tag a0 a1 mw

def mkBVar (d : DualArena) (idx : UInt32) : DualArena × ExprId :=
  d.mkExprHC etagBVar idx 0 (packMeta (idx.toNat + 1) 0 false false false 0)

def mkFVar (d : DualArena) (lvl : UInt32) (ty : ExprId) : DualArena × ExprId :=
  let lvl := lvl ||| (0 : UInt32)
  let ty := ty ||| (0 : UInt32)
  if ((lvl ||| ty) &&& (0xE0000000 : UInt32)) == (0 : UInt32) then
    let key := packTagPair32 etagFVar lvl ty
    let locHit := d.locExprs.hc.getRaw key
    if locHit != notFound32 then (d, locHit)
    else
      let mt := d.exprMeta ty
      let fv := natMax (lvl.toNat + 1) (metaFVarBound mt)
      let mw := packMeta 0 fv (metaHasLP mt) false false 0
      d.pushExprHC etagFVar lvl ty mw key
  else
    let mt := d.exprMeta ty
    let fv := natMax (lvl.toNat + 1) (metaFVarBound mt)
    let mw := packMeta 0 fv (metaHasLP mt) false false 0
    d.pushExprNoHC etagFVar lvl ty mw

def mkSort (d : DualArena) (u : LevelId) : DualArena × ExprId :=
  d.mkExprHC etagSort u 0 (packMeta 0 0 (d.lvlHasParam u) false false 0)

def mkConst0 (d : DualArena) (cid : ConstId) : DualArena × ExprId :=
  d.mkExprHC etagConst cid 0 0

def mkConst1 (d : DualArena) (cid : ConstId) (u0 : LevelId) : DualArena × ExprId :=
  d.mkExprHC etagConst1 cid u0 (if d.lvlHasParam u0 then metaFlagLP else 0)

def mkConst (d : DualArena) (cid : ConstId) (us : Array LevelId) : DualArena × ExprId :=
  let cid := cid ||| (0 : UInt32)
  if us.size == 0 then
    d.mkConst0 cid
  else if us.size == 1 then
    d.mkConst1 cid (us.getD 0 0)
  else
    let key := keyConstMulti cid us
    let locHit := d.locExprs.hc.getRaw key
    if isConstMultiHit d locHit cid us then (d, locHit)
    else
      let envHit := d.envHc.getRaw key
      if isConstMultiHit d envHit cid us then (d, envHit)
      else
        let (d1, sl, hp) := d.pushLvlSlice us
        if sl == notFound32 then (d1, notFound32)
        else
          let sl := sl ||| (0 : UInt32)
          let mw := packMeta 0 0 hp false false 0
          if locHit == notFound32 then d1.pushExprHC etagConst cid sl mw key
          else d1.pushExprNoHC etagConst cid sl mw

def mkApp (d : DualArena) (fn arg : ExprId) : DualArena × ExprId :=
  let fn := fn ||| (0 : UInt32)
  let arg := arg ||| (0 : UInt32)
  if ((fn ||| arg) &&& (0xE0000000 : UInt32)) == (0 : UInt32) then
    let key := packTagPair32 etagApp fn arg
    let locHit := d.locExprs.hc.getRaw key
    if locHit != notFound32 then (d, locHit)
    else
      let mayInEnv := u32Lt fn d.exprBase32 && u32Lt arg d.exprBase32
      let envHit := if mayInEnv then d.envHc.getRaw key else notFound32
      if envHit != notFound32 then (d, envHit)
      else
        let mf := d.exprMeta fn
        let ma := d.exprMeta arg
        let mw := packMetaFlags
          (natMax (metaBVarBound mf) (metaBVarBound ma))
          (natMax (metaFVarBound mf) (metaFVarBound ma))
          ((mf ||| ma) &&& metaFlagMask)
        d.pushExprHC etagApp fn arg mw key
  else
    let mf := d.exprMeta fn
    let ma := d.exprMeta arg
    let mw := packMetaFlags
      (natMax (metaBVarBound mf) (metaBVarBound ma))
      (natMax (metaFVarBound mf) (metaFVarBound ma))
      ((mf ||| ma) &&& metaFlagMask)
    d.pushExprNoHC etagApp fn arg mw

def mkBinder (d : DualArena) (tag : UInt8) (ty body : ExprId) : DualArena × ExprId :=
  let tag := tag ||| (0 : UInt8)
  let ty := ty ||| (0 : UInt32)
  let body := body ||| (0 : UInt32)
  if LevelArena.isExactTagPair tag ty body then
    let key := packTagPair32 tag ty body
    let locHit := d.locExprs.hc.getRaw key
    if locHit != notFound32 then (d, locHit)
    else
      let mayInEnv := u32Lt ty d.exprBase32 && u32Lt body d.exprBase32
      let envHit := if mayInEnv then d.envHc.getRaw key else notFound32
      if envHit != notFound32 then (d, envHit)
      else
        let mt := d.exprMeta ty
        let mb := d.exprMeta body
        let bb := natMax (metaBVarBound mt) (decBound20 (metaBVarBound mb))
        let mw := packMetaFlags bb
          (natMax (metaFVarBound mt) (metaFVarBound mb))
          ((mt ||| mb) &&& metaFlagMask)
        d.pushExprHC tag ty body mw key
  else
    let mt := d.exprMeta ty
    let mb := d.exprMeta body
    let bb := natMax (metaBVarBound mt) (decBound20 (metaBVarBound mb))
    let mw := packMetaFlags bb
      (natMax (metaFVarBound mt) (metaFVarBound mb))
      ((mt ||| mb) &&& metaFlagMask)
    d.pushExprNoHC tag ty body mw

@[inline] def mkLam (d : DualArena) (ty body : ExprId) (_pwCode : UInt32 := 0) : DualArena × ExprId :=
  d.mkBinder etagLam ty body

@[inline] def mkForallE (d : DualArena) (ty body : ExprId) (_pwCode : UInt32 := 0) : DualArena × ExprId :=
  d.mkBinder etagForallE ty body

def pushLetE (d : DualArena) (ty val body : ExprId) (key : UInt64) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushLetE d ty val body key k
    else
      let exNat := d.envExprs.extra0.size + d.locExprs.extra0.size
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx exNat || !LevelArena.fitsU31Idx idNat then (d, notFound32)
      else
        let mt := d.exprMeta ty
        let mv := d.exprMeta val
        let mb := d.exprMeta body
        let bb := natMax (natMax (metaBVarBound mt) (metaBVarBound mv)) (decBound20 (metaBVarBound mb))
        let fb := natMax (natMax (metaFVarBound mt) (metaFVarBound mv)) (metaFVarBound mb)
        let mw := packMetaFlags bb fb (((mt ||| mv ||| mb) &&& metaFlagLP) ||| metaFlagLetBoth)
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let exIdx := (UInt32.ofNat exNat) ||| (0 : UInt32)
        let id := UInt32.ofNat idNat
        let le' : ExprArena :=
          ⟨tags.push etagLetE, arg0.push ty, arg1.push exIdx,
           metaLo.push mw.toUInt32, metaHi.push (mw >>> (32 : UInt64)).toUInt32,
           lvlSlices, extra0.push val, extra1.push body, natPool, strOff, strBytes, hc.insert key id⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

def mkLetECore (d : DualArena) (ty val body : ExprId) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then mkLetECore d ty val body k
    else
      let ty := ty ||| (0 : UInt32)
      let val := val ||| (0 : UInt32)
      let body := body ||| (0 : UInt32)
      let key := keyLetE ty val body
      let locHit := d.locExprs.hc.getRaw key
      if isLetEHit d locHit ty val body then (d, locHit)
      else
        let mayInEnv := u32Lt ty d.exprBase32 && u32Lt val d.exprBase32 && u32Lt body d.exprBase32
        let envHit := if mayInEnv then d.envHc.getRaw key else notFound32
        if isLetEHit d envHit ty val body then (d, envHit)
        else d.pushLetE ty val body key 1

@[inline] def mkLetE (d : DualArena) (ty val body : ExprId) : DualArena × ExprId :=
  d.mkLetECore ty val body 1

def pushNatLit (d : DualArena) (key : UInt64) (n : Nat) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushNatLit d key n k
    else
      let nNat := d.envExprs.natPool.size + d.locExprs.natPool.size
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx nNat || !LevelArena.fitsU31Idx idNat then (d, notFound32)
      else
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let nIdx := (UInt32.ofNat nNat) ||| (0 : UInt32)
        let id := UInt32.ofNat idNat
        let le' : ExprArena :=
          ⟨tags.push etagNatLit, arg0.push nIdx, arg1.push (0 : UInt32), metaLo.push (0 : UInt32), metaHi.push (0 : UInt32),
           lvlSlices, extra0, extra1, natPool.push n, strOff, strBytes, hc.insert key id⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

def mkNatLitCore (d : DualArena) (key : UInt64) (n : Nat) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then mkNatLitCore d key n k
    else
      let locHit := d.locExprs.hc.getRaw key
      if isNatLitHit d locHit n then (d, locHit)
      else
        let envHit := d.envHc.getRaw key
        if isNatLitHit d envHit n then (d, envHit)
        else d.pushNatLit key n 1

def mkNatLit (d : DualArena) (n : Nat) : DualArena × ExprId :=
  d.mkNatLitCore (keyNatLit n) n 1

def pushStrLit (d : DualArena) (key : UInt64) (bs : Array UInt8) : Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushStrLit d key bs k
    else
      let sNat := d.envExprs.strOff.size + d.locExprs.strOff.size
      let startNat := d.envExprs.strBytes.size + d.locExprs.strBytes.size
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx sNat || !LevelArena.fitsU31Idx bs.size ||
          !LevelArena.fitsU31Idx (startNat + bs.size) || !LevelArena.fitsU31Idx idNat then
        (d, notFound32)
      else
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let sIdx := (UInt32.ofNat sNat) ||| (0 : UInt32)
        let start := (UInt32.ofNat startNat) ||| (0 : UInt32)
        let slen32 := (UInt32.ofNat bs.size) ||| (0 : UInt32)
        let id := UInt32.ofNat idNat
        let sb' := appendBytesLoop bs bs.size 0 strBytes
        let le' : ExprArena :=
          ⟨tags.push etagStrLit, arg0.push sIdx, arg1.push slen32, metaLo.push (0 : UInt32), metaHi.push (0 : UInt32),
           lvlSlices, extra0, extra1, natPool, strOff.push start, sb', hc.insert key id⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

def mkStrLit (d : DualArena) (bs : Array UInt8) : DualArena × ExprId :=
  let key := keyStrLit bs
  let locHit := d.locExprs.hc.getRaw key
  if isStrLitHit d locHit bs then (d, locHit)
  else
    let envHit := d.envHc.getRaw key
    if isStrLitHit d envHit bs then (d, envHit)
    else d.pushStrLit key bs 1

def pushProj (d : DualArena) (structCid fieldIdx : UInt32) (sub : ExprId) (key : UInt64) :
    Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then pushProj d structCid fieldIdx sub key k
    else
      let exNat := d.envExprs.extra0.size + d.locExprs.extra0.size
      let idNat := d.exprBase32.toNat + d.locExprs.tags.size
      if !LevelArena.fitsU31Idx exNat || !LevelArena.fitsU31Idx idNat then (d, notFound32)
      else
        let mw := d.exprMeta sub ||| metaFlagLetProj
        let ⟨envBox, locLevels, locExprs, lvlBase32, exprBase32⟩ := d
        let ⟨tags, arg0, arg1, metaLo, metaHi, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ := locExprs
        let exIdx := (UInt32.ofNat exNat) ||| (0 : UInt32)
        let id := UInt32.ofNat idNat
        let le' : ExprArena :=
          ⟨tags.push etagProj, arg0.push structCid, arg1.push exIdx,
           metaLo.push mw.toUInt32, metaHi.push (mw >>> (32 : UInt64)).toUInt32,
           lvlSlices, extra0.push fieldIdx, extra1.push sub, natPool, strOff, strBytes, hc.insert key id⟩
        (⟨envBox, locLevels, le', lvlBase32, exprBase32⟩, id)

def mkProjCore (d : DualArena) (structCid fieldIdx : UInt32) (sub : ExprId) :
    Nat → DualArena × ExprId
  | 0 => (d, notFound32)
  | k + 1 =>
    if k != 0 then mkProjCore d structCid fieldIdx sub k
    else
      let structCid := structCid ||| (0 : UInt32)
      let fieldIdx := fieldIdx ||| (0 : UInt32)
      let sub := sub ||| (0 : UInt32)
      let key := keyProj structCid fieldIdx sub
      let locHit := d.locExprs.hc.getRaw key
      if isProjHit d locHit structCid fieldIdx sub then (d, locHit)
      else
        let envHit := if u32Lt sub d.exprBase32 then d.envHc.getRaw key else notFound32
        if isProjHit d envHit structCid fieldIdx sub then (d, envHit)
        else d.pushProj structCid fieldIdx sub key 1

@[inline] def mkProj (d : DualArena) (structCid fieldIdx : UInt32) (sub : ExprId) :
    DualArena × ExprId :=
  d.mkProjCore structCid fieldIdx sub 1

/-- Number of universe level arguments of a `.const` (`etagConst` or `etagConst1`) node. -/
@[inline] def constNumLvls (d : DualArena) (e : ExprId) : Nat :=
  if d.exprTag e == etagConst1 then 1 else sliceLen (d.exprArg1 e)

/-- Extract level arguments of a `.const` (`etagConst` or `etagConst1`) node. -/
def constLevelsLoop (d : DualArena) (start len : Nat) :
    Nat → Nat → Array LevelId → Array LevelId
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble len i then acc
    else constLevelsLoop d start len fuel (i + 1) (acc.push ((d.lvlSliceAt (start + i)) ||| (0 : UInt32)))

def constLevels (d : DualArena) (e : ExprId) : Array LevelId :=
  if d.exprTag e == etagConst1 then singletonLvlArr (d.exprArg1 e)
  else
    let sl := d.exprArg1 e
    let start := sliceStart sl
    let len := sliceLen sl
    constLevelsLoop d start len len 0 (emptyU32 len)

end DualArena

/-! ## Direct Phase-A `EnvX` Builder Helpers

During Phase A, declarations are interned directly into `env.levels` / `env.exprs`
so the entire global environment lives in ONE flat arena ready for immortalization. -/

namespace EnvX

def mkLevel (env : EnvX) (tag : UInt8) (x y : UInt32) (flags : UInt8) : EnvX × LevelId :=
  let ⟨levels, exprs, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
  let (ls', id) := levels.internRaw 0 tag x y flags
  (⟨ls', exprs, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def mkLvlZero (env : EnvX) : EnvX × LevelId := (env, 0)
def mkLvlSucc (env : EnvX) (u : LevelId) : EnvX × LevelId :=
  env.mkLevel ltagSucc u 0 ((env.levels.flagsAt u.toNat &&& lflagHasParam) ||| lflagNeverZero)
def mkLvlParam (env : EnvX) (p : UInt32) : EnvX × LevelId :=
  env.mkLevel ltagParam p 0 lflagHasParam
def mkLvlMaxCore : Nat → EnvX → LevelId → LevelId → EnvX × LevelId
  | 0, env, u, v =>
    let fu := env.levels.flagsAt u.toNat
    let fv := env.levels.flagsAt v.toNat
    let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
    env.mkLevel ltagMax u v fl
  | fuel + 1, env, u, v =>
    if u == v then (env, u)
    else
      let fu := env.levels.flagsAt u.toNat
      if (fu &&& lflagAlwaysZero) != 0 then (env, v)
      else
        let fv := env.levels.flagsAt v.toNat
        if (fv &&& lflagAlwaysZero) != 0 then (env, u)
        else if env.levels.tagAt u.toNat == ltagSucc && env.levels.tagAt v.toNat == ltagSucc then
          let (env1, m) := mkLvlMaxCore fuel env (env.levels.arg0At u.toNat) (env.levels.arg0At v.toNat)
          env1.mkLvlSucc m
        else
          let fl := (fu ||| fv) &&& (5 : UInt8)
          env.mkLevel ltagMax u v fl
def mkLvlMax (env : EnvX) (u v : LevelId) : EnvX × LevelId :=
  mkLvlMaxCore (16 + env.levels.size) env u v
def mkLvlIMax (env : EnvX) (u v : LevelId) : EnvX × LevelId :=
  let fv := env.levels.flagsAt v.toNat
  if (fv &&& lflagAlwaysZero) != 0 then (env, 0)
  else if (fv &&& lflagNeverZero) != 0 then env.mkLvlMax u v
  else
    let fu := env.levels.flagsAt u.toNat
    if (fu &&& lflagAlwaysZero) != 0 then (env, v)
    else if env.levels.tagAt u.toNat == ltagSucc &&
        env.levels.isAlwaysZeroAt (env.levels.arg0At u.toNat).toNat then (env, v)
    else if u == v then (env, u)
    else env.mkLevel ltagIMax u v ((fu ||| fv) &&& lflagHasParam)

def mkExprDirect (env : EnvX) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) (useHc : Bool) :
    EnvX × ExprId :=
  if useHc && LevelArena.isExactTagPair tag a0 a1 then
    let key := packTagPair32 tag a0 a1
    let hit := env.envHc.getRaw key
    if hit != notFound32 && env.exprs.tagAt hit == tag && env.exprs.arg0At hit == a0 &&
        env.exprs.arg1At hit == a1 && env.exprs.metaAt hit == mw then (env, hit)
    else
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let (ea', id) := ea.pushNode tag a0 a1 mw.toUInt32 (mw >>> (32 : UInt64)).toUInt32
      let hc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
      (⟨levels, ea', hc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)
  else
    let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
    let (ea', id) := ea.pushNode tag a0 a1 mw.toUInt32 (mw >>> (32 : UInt64)).toUInt32
    (⟨levels, ea', envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def pushEnvLvlSliceLoop (ls : EnvLevelArena) (us : Array LevelId) :
    Nat → Nat → Array Nat → Bool → Array Nat × Bool
  | 0, _, acc, hp => (acc, hp)
  | fuel + 1, i, acc, hp =>
    if Nat.ble us.size i then (acc, hp)
    else
      let u := us.getD i 0
      pushEnvLvlSliceLoop ls us fuel (i + 1) (acc.push u.toNat) (hp || ls.hasParamAt u.toNat)

def pushLvlSlice (env : EnvX) (us : Array LevelId) : EnvX × UInt32 × Bool :=
  if us.size == 0 then (env, 0, false)
  else
    let start := env.exprs.lvlSlices.size
    if !Nat.blt start 0x03FFFFFF || !Nat.blt us.size 64 || !Nat.blt (start + us.size) 0x04000000 then
      (env, notFound32, false)
    else
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
      let (sl', hp) := pushEnvLvlSliceLoop levels us us.size 0 lvlSlices false
      let ea' : PagedExprArena := ⟨pages, emptyPg, totalSize, sl', extra0, extra1, natPool, strOff, strBytes⟩
      (⟨levels, ea', envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩,
       packSlice start us.size, hp)

def mkBVar (env : EnvX) (idx : UInt32) : EnvX × ExprId :=
  env.mkExprDirect etagBVar idx 0 (packMeta (idx.toNat + 1) 0 false false false 0) true

def mkSort (env : EnvX) (u : LevelId) : EnvX × ExprId :=
  env.mkExprDirect etagSort u 0 (packMeta 0 0 (env.levels.hasParamAt u.toNat) false false 0) true

def lvlSliceMatchesEnvLoop (ea : PagedExprArena) (start : Nat) (us : Array LevelId) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    if Nat.ble us.size i then true
    else if !Nat.beq (ea.lvlSlices.getD (start + i) 0) (us.getD i 0).toNat then false
    else lvlSliceMatchesEnvLoop ea start us k (i + 1)

@[inline] def isEnvConstMultiHit (ea : PagedExprArena) (id : ExprId) (cid : ConstId) (us : Array LevelId) : Bool :=
  if id == notFound32 then false
  else
    if ea.tagAt id != etagConst || ea.arg0At id != cid then false
    else
      let sl := ea.arg1At id
      if sliceLen sl != us.size then false
      else lvlSliceMatchesEnvLoop ea (sliceStart sl) us us.size 0

def strBytesMatchEnvLoop (ea : PagedExprArena) (start : Nat) (bs : Array UInt8) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    if Nat.ble bs.size i then true
    else if !Nat.beq (ea.strBytes.getD (start + i) 0) (bs.getD i 0).toNat then false
    else strBytesMatchEnvLoop ea start bs k (i + 1)

@[inline] def mkConst0 (env : EnvX) (cid : ConstId) : EnvX × ExprId :=
  env.mkExprDirect etagConst cid 0 0 true

@[inline] def mkConst1 (env : EnvX) (cid : ConstId) (u0 : LevelId) : EnvX × ExprId :=
  env.mkExprDirect etagConst1 cid u0 (if env.levels.hasParamAt u0.toNat then metaFlagLP else 0) true

def mkConst (env : EnvX) (cid : ConstId) (us : Array LevelId) : EnvX × ExprId :=
  if us.size == 0 then
    env.mkConst0 cid
  else if us.size == 1 then
    env.mkConst1 cid (us.getD 0 0)
  else
    let key := DualArena.keyConstMulti cid us
    let hit := env.envHc.getRaw key
    if isEnvConstMultiHit env.exprs hit cid us then (env, hit)
    else
      let (env1, sl, hp) := env.pushLvlSlice us
      if sl == notFound32 then (env1, notFound32)
      else
        let mw := packMeta 0 0 hp false false 0
        let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env1
        let (ea', id) := ea.pushNode etagConst cid sl mw.toUInt32 (mw >>> (32 : UInt64)).toUInt32
        let envHc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
        (⟨levels, ea', envHc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def mkApp (env : EnvX) (fn arg : ExprId) : EnvX × ExprId :=
  let mf := env.exprs.metaAt fn
  let ma := env.exprs.metaAt arg
  let mw := packMetaFlags
    (natMax (metaBVarBound mf) (metaBVarBound ma))
    (natMax (metaFVarBound mf) (metaFVarBound ma))
    ((mf ||| ma) &&& metaFlagMask)
  env.mkExprDirect etagApp fn arg mw true

def mkLam (env : EnvX) (ty body : ExprId) (_pwCode : UInt32 := 0) : EnvX × ExprId :=
  let mt := env.exprs.metaAt ty
  let mb := env.exprs.metaAt body
  let bb := natMax (metaBVarBound mt) (decBound20 (metaBVarBound mb))
  let mw := packMetaFlags bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    ((mt ||| mb) &&& metaFlagMask)
  env.mkExprDirect etagLam ty body mw true

def mkForallE (env : EnvX) (ty body : ExprId) (_pwCode : UInt32 := 0) : EnvX × ExprId :=
  let mt := env.exprs.metaAt ty
  let mb := env.exprs.metaAt body
  let bb := natMax (metaBVarBound mt) (decBound20 (metaBVarBound mb))
  let mw := packMetaFlags bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    ((mt ||| mb) &&& metaFlagMask)
  env.mkExprDirect etagForallE ty body mw true

def appendEnvBytesLoop : Nat → Nat → Array UInt8 → Array Nat → Array Nat
  | 0, _, _, acc => acc
  | k + 1, i, src, acc =>
    if Nat.ble src.size i then acc
    else appendEnvBytesLoop k (i + 1) src (acc.push (src.getD i 0).toNat)

def mkLetE (env : EnvX) (ty val body : ExprId) : EnvX × ExprId :=
  let key := DualArena.keyLetE ty val body
  let hit := env.envHc.getRaw key
  if hit != notFound32 && env.exprs.tagAt hit == etagLetE && env.exprs.arg0At hit == ty &&
      Nat.beq (env.exprs.extra0.getD (env.exprs.arg1At hit).toNat 0) val.toNat &&
      Nat.beq (env.exprs.extra1.getD (env.exprs.arg1At hit).toNat 0) body.toNat then
    (env, hit)
  else
    if !LevelArena.fitsU31Idx env.exprs.extra0.size then (env, notFound32)
    else
      let mt := env.exprs.metaAt ty
      let mv := env.exprs.metaAt val
      let mb := env.exprs.metaAt body
      let bb := natMax (natMax (metaBVarBound mt) (metaBVarBound mv)) (decBound20 (metaBVarBound mb))
      let fb := natMax (natMax (metaFVarBound mt) (metaFVarBound mv)) (metaFVarBound mb)
      let mw := packMetaFlags bb fb (((mt ||| mv ||| mb) &&& metaFlagLP) ||| metaFlagLetBoth)
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
      let exIdx := UInt32.ofNat extra0.size
      let ea0 : PagedExprArena := ⟨pages, emptyPg, totalSize, lvlSlices, extra0.push val.toNat, extra1.push body.toNat, natPool, strOff, strBytes⟩
      let (ea', id) := ea0.pushNode etagLetE ty exIdx mw.toUInt32 (mw >>> (32 : UInt64)).toUInt32
      let envHc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
      (⟨levels, ea', envHc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def mkNatLit (env : EnvX) (n : Nat) : EnvX × ExprId :=
  let key := DualArena.keyNatLit n
  let hit := env.envHc.getRaw key
  if hit != notFound32 && env.exprs.tagAt hit == etagNatLit &&
      Nat.beq (env.exprs.natPool.getD (env.exprs.arg0At hit).toNat 0) n then
    (env, hit)
  else
    if !LevelArena.fitsU31Idx env.exprs.natPool.size then (env, notFound32)
    else
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
      let nIdx := UInt32.ofNat natPool.size
      let ea0 : PagedExprArena := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool.push n, strOff, strBytes⟩
      let (ea', id) := ea0.pushNode etagNatLit nIdx 0 0 0
      let envHc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
      (⟨levels, ea', envHc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def mkStrLit (env : EnvX) (bs : Array UInt8) : EnvX × ExprId :=
  let key := DualArena.keyStrLit bs
  let hit := env.envHc.getRaw key
  if hit != notFound32 && env.exprs.tagAt hit == etagStrLit &&
      (env.exprs.arg1At hit).toNat == bs.size &&
      strBytesMatchEnvLoop env.exprs (env.exprs.strOff.getD (env.exprs.arg0At hit).toNat 0) bs bs.size 0 then
    (env, hit)
  else
    if !LevelArena.fitsU31Idx env.exprs.strOff.size || !LevelArena.fitsU31Idx bs.size ||
        !LevelArena.fitsU31Idx (env.exprs.strBytes.size + bs.size) then (env, notFound32)
    else
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
      let sIdx := UInt32.ofNat strOff.size
      let start := strBytes.size
      let sb' := appendEnvBytesLoop bs.size 0 bs strBytes
      let ea0 : PagedExprArena := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff.push start, sb'⟩
      let (ea', id) := ea0.pushNode etagStrLit sIdx (UInt32.ofNat bs.size) 0 0
      let envHc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
      (⟨levels, ea', envHc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

def mkProj (env : EnvX) (structCid fieldIdx : UInt32) (sub : ExprId) : EnvX × ExprId :=
  let key := DualArena.keyProj structCid fieldIdx sub
  let hit := env.envHc.getRaw key
  if hit != notFound32 && env.exprs.tagAt hit == etagProj && env.exprs.arg0At hit == structCid &&
      Nat.beq (env.exprs.extra0.getD (env.exprs.arg1At hit).toNat 0) fieldIdx.toNat &&
      Nat.beq (env.exprs.extra1.getD (env.exprs.arg1At hit).toNat 0) sub.toNat then
    (env, hit)
  else
    if !LevelArena.fitsU31Idx env.exprs.extra0.size then (env, notFound32)
    else
      let mw := env.exprs.metaAt sub ||| metaFlagLetProj
      let ⟨levels, ea, envHc, consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩ := env
      let ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes⟩ := ea
      let exIdx := UInt32.ofNat extra0.size
      let ea0 : PagedExprArena := ⟨pages, emptyPg, totalSize, lvlSlices, extra0.push fieldIdx.toNat, extra1.push sub.toNat, natPool, strOff, strBytes⟩
      let (ea', id) := ea0.pushNode etagProj structCid exIdx mw.toUInt32 (mw >>> (32 : UInt64)).toUInt32
      let envHc' := if id != notFound32 && hit == notFound32 then envHc.insert key id else envHc
      (⟨levels, ea', envHc', consts, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot, hasAnd⟩, id)

end EnvX

end Ix.Experimental.X86
