module

public import IxCK.Kernel.X86.Table

@[expose] public section

/-!
# Arena-Indexed, Hash-Consed DAG Representation (`IxCK.Kernel.X86.Arena`)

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

namespace Ix.Kernel.X86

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

/-- Structure-of-Arrays hash-consed universe level arena.
Index `0` is always `.zero` when initialized via `LevelArena.empty`. -/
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
  let tags := (Array.emptyWithCapacity c).push ltagZero
  let arg0 := (Array.emptyWithCapacity c).push (0 : UInt32)
  let arg1 := (Array.emptyWithCapacity c).push (0 : UInt32)
  let hasParam := (Array.emptyWithCapacity c).push (0 : UInt8)
  let hc := (Map64.empty 64).insert (packTagPair32 ltagZero 0 0) 0
  { tags, arg0, arg1, hasParam, hc }

@[inline] def size (a : LevelArena) : Nat := a.tags.size
@[inline] def tagAt (a : LevelArena) (i : Nat) : UInt8 := a.tags.getD i ltagZero
@[inline] def arg0At (a : LevelArena) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At (a : LevelArena) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def hasParamAt (a : LevelArena) (i : Nat) : Bool := (a.hasParam.getD i 0) != 0

def internRaw (a : LevelArena) (base : Nat) (tag : UInt8) (x y : UInt32) (hp : Bool) :
    LevelArena × LevelId :=
  let key := packTagPair32 tag x y
  let hit := a.hc.getRaw key
  if hit != notFound32 then (a, hit)
  else
    let id := UInt32.ofNat (base + a.tags.size)
    let a' : LevelArena :=
      { tags := a.tags.push tag
        arg0 := a.arg0.push x
        arg1 := a.arg1.push y
        hasParam := a.hasParam.push (if hp then 1 else 0)
        hc := a.hc.insert key id }
    (a', id)

end LevelArena

/-! ## Flat `LevelId` Slice Pool (`LvlPool`)

Constant applications `.const cid [u₀, ..., uₖ₋₁]` reference a slice
`(start, len)` packed into one `UInt32` (`start` in low 24 bits, `len` in top 8 bits)
inside a flat `Array UInt32` — zero `List Level` heap cells! -/

@[inline] def packSlice (start len : Nat) : UInt32 :=
  ((UInt32.ofNat len &&& (0xFF : UInt32)) <<< (24 : UInt32)) |||
  (UInt32.ofNat start &&& (0x00FFFFFF : UInt32))

@[inline] def sliceStart (p : UInt32) : Nat := (p &&& (0x00FFFFFF : UInt32)).toNat
@[inline] def sliceLen   (p : UInt32) : Nat := (p >>> (24 : UInt32)).toNat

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

@[inline] def packMeta (bv fv : Nat) (hasLP hasLet hasLetProj : Bool) (pwCode : UInt32) : UInt64 :=
  let w0 := clamp20 bv
  let w1 := clamp20 fv <<< (20 : UInt64)
  let w2 := if hasLP then ((1 : UInt64) <<< (40 : UInt64)) else 0
  let w3 := if hasLet then ((1 : UInt64) <<< (41 : UInt64)) else 0
  let w4 := if hasLetProj then ((1 : UInt64) <<< (42 : UInt64)) else 0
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

/-- Structure-of-Arrays hash-consed expression DAG arena.
All hot arrays are packed `.w8` / `.w32` / `.w64`; arbitrary-precision `Nat` literals
live in `natPool : Array Nat` (backed by `--nat-cells` `IxCC.BigNat`). -/
structure ExprArena where
  tags      : Array UInt8
  arg0      : Array UInt32
  arg1      : Array UInt32
  metaW     : Array UInt64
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
  { tags      := Array.emptyWithCapacity c
    arg0      := Array.emptyWithCapacity c
    arg1      := Array.emptyWithCapacity c
    metaW     := Array.emptyWithCapacity c
    lvlSlices := Array.emptyWithCapacity 64
    extra0    := Array.emptyWithCapacity 16
    extra1    := Array.emptyWithCapacity 16
    natPool   := Array.emptyWithCapacity 16
    strOff    := Array.emptyWithCapacity 8
    strBytes  := Array.emptyWithCapacity 32
    hc        := Map64.empty (c * 2) }

@[inline] def size (a : ExprArena) : Nat := a.tags.size
@[inline] def tagAt (a : ExprArena) (i : Nat) : UInt8 := a.tags.getD i etagBVar
@[inline] def arg0At (a : ExprArena) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At (a : ExprArena) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def metaAt (a : ExprArena) (i : Nat) : UInt64 := a.metaW.getD i 0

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
  ctorCid : ConstId
  nfields : UInt32
  rhs     : ExprId
  isK     : Bool := false
  deriving Inhabited

/-- Projection table metadata for a single-constructor structure. -/
structure ProjEntryX where
  structCid  : ConstId
  ctorCid    : ConstId
  numParams  : UInt32
  numFields  : UInt32
  fieldTypes : Array ExprId
  deriving Inhabited

/-- Dense constant entry stored at `EnvX.consts[cid]`. -/
structure ConstEntry where
  kind       : UInt8
  numLvls    : UInt32
  typeId     : ExprId
  valueId    : ExprId        -- defn / thm / opaque value (or 0)
  hintKind   : UInt8         -- hintOpaque / hintAbbrev / hintRegular
  hintHeight : UInt32        -- height when hintRegular
  numParams  : UInt32        -- ind / ctor / rec
  numFields  : UInt32        -- ctor nFields / rec majorIdx
  rulePrefix : UInt32        -- rec rulePrefix
  isK        : Bool          -- rec K-like
  rules      : Array RecRuleX
  proj       : Option ProjEntryX
  deriving Inhabited

def emptyConstEntry : ConstEntry :=
  { kind := ckindEmpty, numLvls := 0, typeId := 0, valueId := 0
    hintKind := hintOpaque, hintHeight := 0, numParams := 0, numFields := 0
    rulePrefix := 0, isK := false, rules := Array.emptyWithCapacity 0, proj := none }

@[inline] def emptyLvlArr : Array LevelId := Array.emptyWithCapacity 0

@[inline] def singletonLvlArr (u : LevelId) : Array LevelId :=
  (Array.emptyWithCapacity 1).push u

/-- Shared read-only global environment built in Phase A, then immortalized
(`rc := 0x80000000` + `mprotect(PROT_READ)`) before Phase B pthread checking. -/
structure EnvX where
  levels    : LevelArena
  exprs     : ExprArena
  consts    : Array ConstEntry
  hasNat    : Bool
  hasNatOps : Bool
  hasStr    : Bool
  hasPUnit  : Bool
  hasEq     : Bool
  hasQuot   : Bool
  deriving Inhabited

def mkEmptyConstsLoop : Nat → Array ConstEntry → Array ConstEntry
  | 0, acc => acc
  | n + 1, acc => mkEmptyConstsLoop n (acc.push emptyConstEntry)

def EnvX.empty (capHint : Nat := 128) : EnvX :=
  let c := if Nat.blt capHint cidFirstUser.toNat then cidFirstUser.toNat else capHint
  { levels    := LevelArena.empty 64
    exprs     := ExprArena.empty 256
    consts    := mkEmptyConstsLoop c (Array.emptyWithCapacity c)
    hasNat    := false
    hasNatOps := false
    hasStr    := false
    hasPUnit  := false
    hasEq     := false
    hasQuot   := false }

/-- Extend `env.consts` if `cid ≥ env.consts.size` and write `ce` at `cid`. -/
def EnvX.setConst (env : EnvX) (cid : ConstId) (ce : ConstEntry) : EnvX :=
  let idx := cid.toNat
  let cs :=
    if Nat.blt idx env.consts.size then
      env.consts.setIfInBounds idx ce
    else
      let need := idx + 1 - env.consts.size
      let grown := mkEmptyConstsLoop need env.consts
      grown.setIfInBounds idx ce
  let hasNat := env.hasNat || cid == cidNatSucc
  let hasNatOps := env.hasNatOps || (Nat.ble cidNatPred.toNat idx && Nat.ble idx cidNatShiftRight.toNat)
  let hasStr := env.hasStr || cid == cidString || cid == cidStringOfList
  let hasPUnit := env.hasPUnit || cid == cidPUnitRec
  let hasEq := env.hasEq || cid == cidEqRec
  let hasQuot := env.hasQuot || cid == cidQuotLift
  { env with consts := cs, hasNat, hasNatOps, hasStr, hasPUnit, hasEq, hasQuot }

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

structure DualArena where
  envLevels : LevelArena
  envExprs  : ExprArena
  locLevels : LevelArena
  locExprs  : ExprArena
  deriving Inhabited

namespace DualArena

def ofEnv (env : EnvX) : DualArena :=
  { envLevels := env.levels
    envExprs  := env.exprs
    locLevels := { tags := Array.emptyWithCapacity 32
                   arg0 := Array.emptyWithCapacity 32
                   arg1 := Array.emptyWithCapacity 32
                   hasParam := Array.emptyWithCapacity 32
                   hc := Map64.empty 64 }
    locExprs  := ExprArena.empty 256 }

@[inline] def lvlBase (d : DualArena) : Nat := d.envLevels.size
@[inline] def exprBase (d : DualArena) : Nat := d.envExprs.size
@[inline] def lvlSliceBase (d : DualArena) : Nat := d.envExprs.lvlSlices.size
@[inline] def extraBase (d : DualArena) : Nat := d.envExprs.extra0.size
@[inline] def natBase (d : DualArena) : Nat := d.envExprs.natPool.size
@[inline] def strOffBase (d : DualArena) : Nat := d.envExprs.strOff.size
@[inline] def strBytesBase (d : DualArena) : Nat := d.envExprs.strBytes.size

@[inline] def lvlTag (d : DualArena) (u : LevelId) : UInt8 :=
  let i := u.toNat
  let b := d.lvlBase
  if Nat.blt i b then d.envLevels.tagAt i else d.locLevels.tagAt (i - b)

@[inline] def lvlArg0 (d : DualArena) (u : LevelId) : UInt32 :=
  let i := u.toNat
  let b := d.lvlBase
  if Nat.blt i b then d.envLevels.arg0At i else d.locLevels.arg0At (i - b)

@[inline] def lvlArg1 (d : DualArena) (u : LevelId) : UInt32 :=
  let i := u.toNat
  let b := d.lvlBase
  if Nat.blt i b then d.envLevels.arg1At i else d.locLevels.arg1At (i - b)

@[inline] def lvlHasParam (d : DualArena) (u : LevelId) : Bool :=
  let i := u.toNat
  let b := d.lvlBase
  if Nat.blt i b then d.envLevels.hasParamAt i else d.locLevels.hasParamAt (i - b)

@[inline] def exprTag (d : DualArena) (e : ExprId) : UInt8 :=
  let i := e.toNat
  let b := d.exprBase
  if Nat.blt i b then d.envExprs.tagAt i else d.locExprs.tagAt (i - b)

@[inline] def exprArg0 (d : DualArena) (e : ExprId) : UInt32 :=
  let i := e.toNat
  let b := d.exprBase
  if Nat.blt i b then d.envExprs.arg0At i else d.locExprs.arg0At (i - b)

@[inline] def exprArg1 (d : DualArena) (e : ExprId) : UInt32 :=
  let i := e.toNat
  let b := d.exprBase
  if Nat.blt i b then d.envExprs.arg1At i else d.locExprs.arg1At (i - b)

@[inline] def exprMeta (d : DualArena) (e : ExprId) : UInt64 :=
  let i := e.toNat
  let b := d.exprBase
  if Nat.blt i b then d.envExprs.metaAt i else d.locExprs.metaAt (i - b)

@[inline] def lvlSliceAt (d : DualArena) (idx : Nat) : LevelId :=
  let b := d.lvlSliceBase
  if Nat.blt idx b then d.envExprs.lvlSlices.getD idx 0
  else d.locExprs.lvlSlices.getD (idx - b) 0

@[inline] def extra0At (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.extraBase
  if Nat.blt idx b then d.envExprs.extra0.getD idx 0
  else d.locExprs.extra0.getD (idx - b) 0

@[inline] def extra1At (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.extraBase
  if Nat.blt idx b then d.envExprs.extra1.getD idx 0
  else d.locExprs.extra1.getD (idx - b) 0

@[inline] def natAt (d : DualArena) (idx : Nat) : Nat :=
  let b := d.natBase
  if Nat.blt idx b then d.envExprs.natPool.getD idx 0
  else d.locExprs.natPool.getD (idx - b) 0

@[inline] def strOffAt (d : DualArena) (idx : Nat) : UInt32 :=
  let b := d.strOffBase
  if Nat.blt idx b then d.envExprs.strOff.getD idx 0
  else d.locExprs.strOff.getD (idx - b) 0

@[inline] def strByteAt (d : DualArena) (idx : Nat) : UInt8 :=
  let b := d.strBytesBase
  if Nat.blt idx b then d.envExprs.strBytes.getD idx 0
  else d.locExprs.strBytes.getD (idx - b) 0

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
    else appendBytesLoop src k (i + 1) (acc.push (src.getD i 0))

/-- Intern a level in the thread-local overlay, checking read-only `envLevels.hc` first! -/
def mkLevel (d : DualArena) (tag : UInt8) (x y : UInt32) (hp : Bool) : DualArena × LevelId :=
  let key := packTagPair32 tag x y
  let envHit := d.envLevels.hc.getRaw key
  if envHit != notFound32 then (d, envHit)
  else
    let (loc', id) := d.locLevels.internRaw d.lvlBase tag x y hp
    ({ d with locLevels := loc' }, id)

@[inline] def mkLvlZero (d : DualArena) : DualArena × LevelId :=
  (d, 0)

@[inline] def mkLvlSucc (d : DualArena) (u : LevelId) : DualArena × LevelId :=
  d.mkLevel ltagSucc u 0 (d.lvlHasParam u)

@[inline] def mkLvlParam (d : DualArena) (p : UInt32) : DualArena × LevelId :=
  d.mkLevel ltagParam p 0 true

@[inline] def mkLvlMax (d : DualArena) (u v : LevelId) : DualArena × LevelId :=
  if u == v then (d, u)
  else if u == 0 then (d, v)
  else if v == 0 then (d, u)
  else d.mkLevel ltagMax u v (d.lvlHasParam u || d.lvlHasParam v)

@[inline] def mkLvlIMax (d : DualArena) (u v : LevelId) : DualArena × LevelId :=
  if v == 0 then (d, 0)
  else if d.lvlTag v == ltagSucc then d.mkLvlMax u v
  else if u == v then (d, u)
  else d.mkLevel ltagIMax u v (d.lvlHasParam u || d.lvlHasParam v)

/-- Push a level slice `[u₀, ..., uₖ₋₁]` into `locExprs.lvlSlices`. -/
def pushLvlSliceLoop (d : DualArena) (us : Array LevelId) :
    Nat → Nat → Array UInt32 → Bool → Array UInt32 × Bool
  | 0, _, acc, hp => (acc, hp)
  | fuel + 1, i, acc, hp =>
    if Nat.ble us.size i then (acc, hp)
    else
      let u := us.getD i 0
      pushLvlSliceLoop d us fuel (i + 1) (acc.push u) (hp || d.lvlHasParam u)

def pushLvlSlice (d : DualArena) (us : Array LevelId) : DualArena × UInt32 × Bool :=
  if us.size == 0 then (d, 0, false)
  else
    let start := d.lvlSliceBase + d.locExprs.lvlSlices.size
    let (sl', hp) := pushLvlSliceLoop d us us.size 0 d.locExprs.lvlSlices false
    ({ d with locExprs := { d.locExprs with lvlSlices := sl' } }, packSlice start us.size, hp)

/-- Hash-cons a 2-arg `Expr` node in the local overlay (checking read-only `envExprs.hc` first!). -/
def mkExprHC (d : DualArena) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) :
    DualArena × ExprId :=
  let key := packTagPair32 tag a0 a1
  let envHit := d.envExprs.hc.getRaw key
  if envHit != notFound32 then
    if d.envExprs.metaAt envHit.toNat == mw then (d, envHit)
    else
      let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
      let le := d.locExprs
      let le' := { le with
        tags := le.tags.push tag, arg0 := le.arg0.push a0, arg1 := le.arg1.push a1
        metaW := le.metaW.push mw }
      ({ d with locExprs := le' }, id)
  else
    let locHit := d.locExprs.hc.getRaw key
    if locHit != notFound32 && d.exprMeta locHit == mw then (d, locHit)
    else
      let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
      let le := d.locExprs
      let le' := { le with
        tags := le.tags.push tag, arg0 := le.arg0.push a0, arg1 := le.arg1.push a1
        metaW := le.metaW.push mw
        hc := le.hc.insert key id }
      ({ d with locExprs := le' }, id)

def mkBVar (d : DualArena) (idx : UInt32) : DualArena × ExprId :=
  d.mkExprHC etagBVar idx 0 (packMeta (idx.toNat + 1) 0 false false false 0)

def mkFVar (d : DualArena) (lvl : UInt32) (ty : ExprId) : DualArena × ExprId :=
  let mt := d.exprMeta ty
  let fv := natMax (lvl.toNat + 1) (metaFVarBound mt)
  d.mkExprHC etagFVar lvl ty (packMeta 0 fv (metaHasLP mt) false false 0)

def mkSort (d : DualArena) (u : LevelId) : DualArena × ExprId :=
  d.mkExprHC etagSort u 0 (packMeta 0 0 (d.lvlHasParam u) false false 0)

def mkConst (d : DualArena) (cid : ConstId) (us : Array LevelId) : DualArena × ExprId :=
  let (d1, sl, hp) := d.pushLvlSlice us
  let mw := packMeta 0 0 hp false false 0
  if us.size == 0 then d1.mkExprHC etagConst cid 0 mw
  else
    let id := UInt32.ofNat (d1.exprBase + d1.locExprs.size)
    let le := d1.locExprs
    let le' := { le with
      tags := le.tags.push etagConst, arg0 := le.arg0.push cid, arg1 := le.arg1.push sl
      metaW := le.metaW.push mw }
    ({ d1 with locExprs := le' }, id)

def mkApp (d : DualArena) (fn arg : ExprId) : DualArena × ExprId :=
  let mf := d.exprMeta fn
  let ma := d.exprMeta arg
  let mw := packMeta
    (natMax (metaBVarBound mf) (metaBVarBound ma))
    (natMax (metaFVarBound mf) (metaFVarBound ma))
    (metaHasLP mf || metaHasLP ma)
    (metaHasLet mf || metaHasLet ma)
    (metaHasLetProj mf || metaHasLetProj ma)
    0
  d.mkExprHC etagApp fn arg mw

def mkLam (d : DualArena) (ty body : ExprId) (pwCode : UInt32 := 0) : DualArena × ExprId :=
  let mt := d.exprMeta ty
  let mb := d.exprMeta body
  let bb := natMax (metaBVarBound mt) (metaBVarBound mb - 1)
  let mw := packMeta bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    (metaHasLP mt || metaHasLP mb)
    (metaHasLet mt || metaHasLet mb)
    (metaHasLetProj mt || metaHasLetProj mb)
    pwCode
  d.mkExprHC etagLam ty body mw

def mkForallE (d : DualArena) (ty body : ExprId) (pwCode : UInt32 := 0) : DualArena × ExprId :=
  let mt := d.exprMeta ty
  let mb := d.exprMeta body
  let bb := natMax (metaBVarBound mt) (metaBVarBound mb - 1)
  let mw := packMeta bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    (metaHasLP mt || metaHasLP mb)
    (metaHasLet mt || metaHasLet mb)
    (metaHasLetProj mt || metaHasLetProj mb)
    pwCode
  d.mkExprHC etagForallE ty body mw

def mkLetE (d : DualArena) (ty val body : ExprId) : DualArena × ExprId :=
  let mt := d.exprMeta ty
  let mv := d.exprMeta val
  let mb := d.exprMeta body
  let bb := natMax (natMax (metaBVarBound mt) (metaBVarBound mv)) (metaBVarBound mb - 1)
  let fb := natMax (natMax (metaFVarBound mt) (metaFVarBound mv)) (metaFVarBound mb)
  let lp := metaHasLP mt || metaHasLP mv || metaHasLP mb
  let mw := packMeta bb fb lp true true 0
  let exIdx := UInt32.ofNat (d.extraBase + d.locExprs.extra0.size)
  let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
  let le := d.locExprs
  let le' := { le with
    tags := le.tags.push etagLetE, arg0 := le.arg0.push ty, arg1 := le.arg1.push exIdx
    metaW := le.metaW.push mw
    extra0 := le.extra0.push val, extra1 := le.extra1.push body }
  ({ d with locExprs := le' }, id)

def mkNatLit (d : DualArena) (n : Nat) : DualArena × ExprId :=
  let nIdx := UInt32.ofNat (d.natBase + d.locExprs.natPool.size)
  let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
  let mw := packMeta 0 0 false false false 0
  let le := d.locExprs
  let le' := { le with
    tags := le.tags.push etagNatLit, arg0 := le.arg0.push nIdx, arg1 := le.arg1.push 0
    metaW := le.metaW.push mw
    natPool := le.natPool.push n }
  ({ d with locExprs := le' }, id)

def mkStrLit (d : DualArena) (bs : Array UInt8) : DualArena × ExprId :=
  let sIdx := UInt32.ofNat (d.strOffBase + d.locExprs.strOff.size)
  let start := UInt32.ofNat (d.strBytesBase + d.locExprs.strBytes.size)
  let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
  let mw := packMeta 0 0 false false false 0
  let le := d.locExprs
  let sb' := appendBytesLoop bs bs.size 0 le.strBytes
  let le' := { le with
    tags := le.tags.push etagStrLit, arg0 := le.arg0.push sIdx
    arg1 := le.arg1.push (UInt32.ofNat bs.size)
    metaW := le.metaW.push mw
    strOff := le.strOff.push start
    strBytes := sb' }
  ({ d with locExprs := le' }, id)

def mkProj (d : DualArena) (structCid fieldIdx : UInt32) (sub : ExprId) : DualArena × ExprId :=
  let ms := d.exprMeta sub
  let mw := packMeta (metaBVarBound ms) (metaFVarBound ms) (metaHasLP ms)
    (metaHasLet ms) true 0
  let exIdx := UInt32.ofNat (d.extraBase + d.locExprs.extra0.size)
  let id := UInt32.ofNat (d.exprBase + d.locExprs.size)
  let le := d.locExprs
  let le' := { le with
    tags := le.tags.push etagProj, arg0 := le.arg0.push structCid, arg1 := le.arg1.push exIdx
    metaW := le.metaW.push mw
    extra0 := le.extra0.push fieldIdx, extra1 := le.extra1.push sub }
  ({ d with locExprs := le' }, id)

/-- Extract level arguments of a `.const` node into an `Array LevelId`. -/
def constLevelsLoop (d : DualArena) (start len : Nat) :
    Nat → Nat → Array LevelId → Array LevelId
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble len i then acc
    else constLevelsLoop d start len fuel (i + 1) (acc.push (d.lvlSliceAt (start + i)))

def constLevels (d : DualArena) (e : ExprId) : Array LevelId :=
  let sl := d.exprArg1 e
  let start := sliceStart sl
  let len := sliceLen sl
  constLevelsLoop d start len len 0 (Array.emptyWithCapacity len)

end DualArena

/-! ## Direct Phase-A `EnvX` Builder Helpers

During Phase A, declarations are interned directly into `env.levels` / `env.exprs`
so the entire global environment lives in ONE flat arena ready for immortalization. -/

namespace EnvX

def mkLevel (env : EnvX) (tag : UInt8) (x y : UInt32) (hp : Bool) : EnvX × LevelId :=
  let (ls', id) := env.levels.internRaw 0 tag x y hp
  ({ env with levels := ls' }, id)

def mkLvlZero (env : EnvX) : EnvX × LevelId := (env, 0)
def mkLvlSucc (env : EnvX) (u : LevelId) : EnvX × LevelId :=
  env.mkLevel ltagSucc u 0 (env.levels.hasParamAt u.toNat)
def mkLvlParam (env : EnvX) (p : UInt32) : EnvX × LevelId :=
  env.mkLevel ltagParam p 0 true
def mkLvlMax (env : EnvX) (u v : LevelId) : EnvX × LevelId :=
  if u == v then (env, u)
  else if u == 0 then (env, v)
  else if v == 0 then (env, u)
  else env.mkLevel ltagMax u v (env.levels.hasParamAt u.toNat || env.levels.hasParamAt v.toNat)
def mkLvlIMax (env : EnvX) (u v : LevelId) : EnvX × LevelId :=
  if v == 0 then (env, 0)
  else if env.levels.tagAt v.toNat == ltagSucc then env.mkLvlMax u v
  else if u == v then (env, u)
  else env.mkLevel ltagIMax u v (env.levels.hasParamAt u.toNat || env.levels.hasParamAt v.toNat)

def mkExprDirect (env : EnvX) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64) (hc : Bool) :
    EnvX × ExprId :=
  let ea := env.exprs
  if hc then
    let key := packTagPair32 tag a0 a1
    let hit := ea.hc.getRaw key
    if hit != notFound32 && ea.metaAt hit.toNat == mw then (env, hit)
    else
      let id := UInt32.ofNat ea.size
      let ea' := { ea with
        tags := ea.tags.push tag, arg0 := ea.arg0.push a0, arg1 := ea.arg1.push a1
        metaW := ea.metaW.push mw, hc := ea.hc.insert key id }
      ({ env with exprs := ea' }, id)
  else
    let id := UInt32.ofNat ea.size
    let ea' := { ea with
      tags := ea.tags.push tag, arg0 := ea.arg0.push a0, arg1 := ea.arg1.push a1
      metaW := ea.metaW.push mw }
    ({ env with exprs := ea' }, id)

def pushEnvLvlSliceLoop (ls : LevelArena) (us : Array LevelId) :
    Nat → Nat → Array UInt32 → Bool → Array UInt32 × Bool
  | 0, _, acc, hp => (acc, hp)
  | fuel + 1, i, acc, hp =>
    if Nat.ble us.size i then (acc, hp)
    else
      let u := us.getD i 0
      pushEnvLvlSliceLoop ls us fuel (i + 1) (acc.push u) (hp || ls.hasParamAt u.toNat)

def pushLvlSlice (env : EnvX) (us : Array LevelId) : EnvX × UInt32 × Bool :=
  if us.size == 0 then (env, 0, false)
  else
    let start := env.exprs.lvlSlices.size
    let (sl', hp) := pushEnvLvlSliceLoop env.levels us us.size 0 env.exprs.lvlSlices false
    ({ env with exprs := { env.exprs with lvlSlices := sl' } }, packSlice start us.size, hp)

def mkBVar (env : EnvX) (idx : UInt32) : EnvX × ExprId :=
  env.mkExprDirect etagBVar idx 0 (packMeta (idx.toNat + 1) 0 false false false 0) true

def mkSort (env : EnvX) (u : LevelId) : EnvX × ExprId :=
  env.mkExprDirect etagSort u 0 (packMeta 0 0 (env.levels.hasParamAt u.toNat) false false 0) true

def mkConst (env : EnvX) (cid : ConstId) (us : Array LevelId) : EnvX × ExprId :=
  let (env1, sl, hp) := env.pushLvlSlice us
  env1.mkExprDirect etagConst cid sl (packMeta 0 0 hp false false 0) (us.size == 0)

def mkApp (env : EnvX) (fn arg : ExprId) : EnvX × ExprId :=
  let mf := env.exprs.metaAt fn.toNat
  let ma := env.exprs.metaAt arg.toNat
  let mw := packMeta
    (natMax (metaBVarBound mf) (metaBVarBound ma))
    (natMax (metaFVarBound mf) (metaFVarBound ma))
    (metaHasLP mf || metaHasLP ma)
    (metaHasLet mf || metaHasLet ma)
    (metaHasLetProj mf || metaHasLetProj ma)
    0
  env.mkExprDirect etagApp fn arg mw true

def mkLam (env : EnvX) (ty body : ExprId) (pwCode : UInt32 := 0) : EnvX × ExprId :=
  let mt := env.exprs.metaAt ty.toNat
  let mb := env.exprs.metaAt body.toNat
  let bb := natMax (metaBVarBound mt) (metaBVarBound mb - 1)
  let mw := packMeta bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    (metaHasLP mt || metaHasLP mb)
    (metaHasLet mt || metaHasLet mb)
    (metaHasLetProj mt || metaHasLetProj mb)
    pwCode
  env.mkExprDirect etagLam ty body mw true

def mkForallE (env : EnvX) (ty body : ExprId) (pwCode : UInt32 := 0) : EnvX × ExprId :=
  let mt := env.exprs.metaAt ty.toNat
  let mb := env.exprs.metaAt body.toNat
  let bb := natMax (metaBVarBound mt) (metaBVarBound mb - 1)
  let mw := packMeta bb
    (natMax (metaFVarBound mt) (metaFVarBound mb))
    (metaHasLP mt || metaHasLP mb)
    (metaHasLet mt || metaHasLet mb)
    (metaHasLetProj mt || metaHasLetProj mb)
    pwCode
  env.mkExprDirect etagForallE ty body mw true

def mkLetE (env : EnvX) (ty val body : ExprId) : EnvX × ExprId :=
  let mt := env.exprs.metaAt ty.toNat
  let mv := env.exprs.metaAt val.toNat
  let mb := env.exprs.metaAt body.toNat
  let bb := natMax (natMax (metaBVarBound mt) (metaBVarBound mv)) (metaBVarBound mb - 1)
  let fb := natMax (natMax (metaFVarBound mt) (metaFVarBound mv)) (metaFVarBound mb)
  let lp := metaHasLP mt || metaHasLP mv || metaHasLP mb
  let mw := packMeta bb fb lp true true 0
  let ea := env.exprs
  let exIdx := UInt32.ofNat ea.extra0.size
  let id := UInt32.ofNat ea.size
  let ea' := { ea with
    tags := ea.tags.push etagLetE, arg0 := ea.arg0.push ty, arg1 := ea.arg1.push exIdx
    metaW := ea.metaW.push mw
    extra0 := ea.extra0.push val, extra1 := ea.extra1.push body }
  ({ env with exprs := ea' }, id)

def mkNatLit (env : EnvX) (n : Nat) : EnvX × ExprId :=
  let ea := env.exprs
  let nIdx := UInt32.ofNat ea.natPool.size
  let id := UInt32.ofNat ea.size
  let mw := packMeta 0 0 false false false 0
  let ea' := { ea with
    tags := ea.tags.push etagNatLit, arg0 := ea.arg0.push nIdx, arg1 := ea.arg1.push 0
    metaW := ea.metaW.push mw
    natPool := ea.natPool.push n }
  ({ env with exprs := ea' }, id)

def mkStrLit (env : EnvX) (bs : Array UInt8) : EnvX × ExprId :=
  let ea := env.exprs
  let sIdx := UInt32.ofNat ea.strOff.size
  let start := UInt32.ofNat ea.strBytes.size
  let id := UInt32.ofNat ea.size
  let mw := packMeta 0 0 false false false 0
  let sb' := DualArena.appendBytesLoop bs bs.size 0 ea.strBytes
  let ea' := { ea with
    tags := ea.tags.push etagStrLit, arg0 := ea.arg0.push sIdx
    arg1 := ea.arg1.push (UInt32.ofNat bs.size)
    metaW := ea.metaW.push mw
    strOff := ea.strOff.push start
    strBytes := sb' }
  ({ env with exprs := ea' }, id)

def mkProj (env : EnvX) (structCid fieldIdx : UInt32) (sub : ExprId) : EnvX × ExprId :=
  let ms := env.exprs.metaAt sub.toNat
  let mw := packMeta (metaBVarBound ms) (metaFVarBound ms) (metaHasLP ms)
    (metaHasLet ms) true 0
  let ea := env.exprs
  let exIdx := UInt32.ofNat ea.extra0.size
  let id := UInt32.ofNat ea.size
  let ea' := { ea with
    tags := ea.tags.push etagProj, arg0 := ea.arg0.push structCid, arg1 := ea.arg1.push exIdx
    metaW := ea.metaW.push mw
    extra0 := ea.extra0.push fieldIdx, extra1 := ea.extra1.push sub }
  ({ env with exprs := ea' }, id)

end EnvX

end Ix.Kernel.X86
