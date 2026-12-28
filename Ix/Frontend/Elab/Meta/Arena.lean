/-
  Ix.Frontend.Elab.Meta.Arena: Hash-consed `LevelId` / `ExprId` term arena for MetaCore v2.

  Design (modeled on Lean 4.37 / leap-elab):
  - Compact 32-bit `LevelId` and `ExprId` handles backed by flat pure `Array` storage.
  - Every interned `ExprId` carries a cached `NodeInfo`:
    * 64-bit structural hash (`hash : UInt64`)
    * 24-bit saturated `looseBVarRange : UInt32` (sticky at `0xFFFFFF`; 0 iff closed)
    * Bitflags (`hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`, `hasLet`, `hasProj`, `hasMData`)
  - Closed subterms and subterms lacking target flags skip traversals in O(1).
  - Generation-stamped direct-mapped memo tables (`GenMemo`) for `instantiate`, `abstract`,
    `liftLooseBVars`, `lowerLooseBVars`, and `substLevelParams` so starting a traversal
    costs O(1) (single generation increment).
  - Exact deterministic bijective round-trip with `Ix.Level` and `Ix.Expr`.

  100% pure, total, deterministic Lean: zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Compact 32-bit Handles & Bitflags -/

/-- Compact 32-bit handle into `TermArena.levels`. -/
structure LevelId where
  raw : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

instance : Hashable LevelId where
  hash id := hash id.raw

instance : Ord LevelId where
  compare a b := compare a.raw b.raw

/-- Compact 32-bit handle into `TermArena.exprs`. -/
structure ExprId where
  raw : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

instance : Hashable ExprId where
  hash id := hash id.raw

instance : Ord ExprId where
  compare a b := compare a.raw b.raw

/-- Bitflag constants for `NodeInfo.flags` and `LevelInfo.flags`. -/
def FLAG_HAS_FVAR        : UInt32 := 0x01
def FLAG_HAS_EXPR_MVAR   : UInt32 := 0x02
def FLAG_HAS_LEVEL_MVAR  : UInt32 := 0x04
def FLAG_HAS_LEVEL_PARAM : UInt32 := 0x08
def FLAG_HAS_LET         : UInt32 := 0x10
def FLAG_HAS_PROJ        : UInt32 := 0x20
def FLAG_HAS_MDATA       : UInt32 := 0x40

/-- Saturated 24-bit loose bound-variable range (sticky under binders). -/
def LBR_SATURATED : UInt32 := 0x00FFFFFF

/-- Deterministic 64-bit hash mixer (SplitMix64 finalizer / golden-ratio mixing). -/
@[inline] def mixHash64 (a b : UInt64) : UInt64 :=
  let c1 : UInt64 := 0x9E3779B97F4A7C15
  let c2 : UInt64 := 0xBF58476D1CE4E5B9
  let c3 : UInt64 := 0x94D049BB133111EB
  let x : UInt64 := a ^^^ (b + c1 + (a <<< 6) + (a >>> 2))
  let x : UInt64 := (x ^^^ (x >>> 30)) * c2
  let x : UInt64 := (x ^^^ (x >>> 27)) * c3
  x ^^^ (x >>> 31)

/-- Pure structural 64-bit hash for `String` over UTF-8 bytes. -/
def hashString64 (s : String) : UInt64 :=
  s.toByteArray.data.foldl (fun acc b => mixHash64 acc b.toUInt64) 0x517CC1B727220A95

/-- Pure structural 64-bit hash for `Ix.Name` (reads no cryptographic hash field). -/
def hashName64 : Ix.Name → UInt64
  | .anonymous _ => 0x1000000000000001
  | .str p s _   => mixHash64 (mixHash64 0x2000000000000003 (hashName64 p)) (hashString64 s)
  | .num p i _   => mixHash64 (mixHash64 0x3000000000000007 (hashName64 p)) i.toUInt64

/-- Pure structural 64-bit hash for `Ix.DataValue`. -/
def hashDataValue64 : Ix.DataValue → UInt64
  | .ofString s => mixHash64 0x401 (hashString64 s)
  | .ofBool b   => mixHash64 0x402 (if b then 1 else 0)
  | .ofName n   => mixHash64 0x403 (hashName64 n)
  | .ofNat n    => mixHash64 0x404 n.toUInt64
  | .ofInt (.ofNat n)   => mixHash64 0x405 n.toUInt64
  | .ofInt (.negSucc n) => mixHash64 0x406 n.toUInt64
  | .ofSyntax _ => 0x407

/-- Pure structural 64-bit hash for `Lean.BinderInfo`. -/
@[inline] def hashBinderInfo64 : Lean.BinderInfo → UInt64
  | .default        => 1
  | .implicit       => 2
  | .strictImplicit => 3
  | .instImplicit   => 4

/-- Saturated `looseBVarRange` decrease under a binder (sticky at `LBR_SATURATED`). -/
@[inline] def decLbr (lbr : UInt32) : UInt32 :=
  if lbr == 0 then 0
  else if lbr >= LBR_SATURATED then LBR_SATURATED
  else lbr - 1

/-- Saturated `looseBVarRange` for `.bvar idx`. -/
@[inline] def bvarLbr (idx : Nat) : UInt32 :=
  if idx + 1 >= LBR_SATURATED.toNat then LBR_SATURATED
  else UInt32.ofNat (idx + 1)

/-- Maximum of two `UInt32` loose bound-variable ranges. -/
@[inline] def maxU32 (a b : UInt32) : UInt32 :=
  if a >= b then a else b

/-! ## Cached Node Metadata (`LevelInfo`, `NodeInfo`) -/

/-- Cached per-node metadata for an interned `LevelId`. -/
structure LevelInfo where
  hash  : UInt64 := 0
  flags : UInt32 := 0
  depth : UInt32 := 0
  deriving BEq, Repr, Inhabited

namespace LevelInfo

@[inline] def hasMVar (info : LevelInfo) : Bool :=
  (info.flags &&& FLAG_HAS_LEVEL_MVAR) != 0

@[inline] def hasParam (info : LevelInfo) : Bool :=
  (info.flags &&& FLAG_HAS_LEVEL_PARAM) != 0

end LevelInfo

/-- Cached per-node metadata for an interned `ExprId`.
    Enables O(1) skipping of closed subterms and subterms without FVars/MVars/LevelParams. -/
structure NodeInfo where
  hash           : UInt64 := 0
  looseBVarRange : UInt32 := 0
  flags          : UInt32 := 0
  deriving BEq, Repr, Inhabited

namespace NodeInfo

@[inline] def hasLooseBVars (info : NodeInfo) : Bool :=
  info.looseBVarRange != 0

@[inline] def hasLooseBVarsAt (info : NodeInfo) (cutoff : Nat) : Bool :=
  info.looseBVarRange.toNat > cutoff

@[inline] def hasFVar (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_FVAR) != 0

@[inline] def hasExprMVar (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_EXPR_MVAR) != 0

@[inline] def hasLevelMVar (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_LEVEL_MVAR) != 0

@[inline] def hasAnyMVar (info : NodeInfo) : Bool :=
  (info.flags &&& (FLAG_HAS_EXPR_MVAR ||| FLAG_HAS_LEVEL_MVAR)) != 0

@[inline] def hasLevelParam (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_LEVEL_PARAM) != 0

@[inline] def hasLet (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_LET) != 0

@[inline] def hasProj (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_PROJ) != 0

@[inline] def hasMData (info : NodeInfo) : Bool :=
  (info.flags &&& FLAG_HAS_MDATA) != 0

end NodeInfo

/-! ## Interned Node Representations (`LevelNode`, `ExprNode`) -/

/-- Hash-consed universe level node referencing child `LevelId`s. -/
inductive LevelNode where
  | zero
  | succ (x : LevelId)
  | max (x y : LevelId)
  | imax (x y : LevelId)
  | param (n : Ix.Name)
  | mvar (n : Ix.Name)
  deriving Repr, Inhabited

def LevelNode.beq : LevelNode → LevelNode → Bool
  | .zero, .zero => true
  | .succ a, .succ b => a == b
  | .max a1 a2, .max b1 b2 => a1 == b1 && a2 == b2
  | .imax a1 a2, .imax b1 b2 => a1 == b1 && a2 == b2
  | .param n1, .param n2 => Name.beqStruct n1 n2
  | .mvar n1, .mvar n2 => Name.beqStruct n1 n2
  | _, _ => false

instance : BEq LevelNode where
  beq := LevelNode.beq

/-- Hash-consed expression node referencing child `ExprId`s and `LevelId`s. -/
inductive ExprNode where
  | bvar (idx : Nat)
  | fvar (name : Ix.Name)
  | mvar (name : Ix.Name)
  | sort (lvl : LevelId)
  | const (name : Ix.Name) (lvls : Array LevelId)
  | app (fn arg : ExprId)
  | lam (name : Ix.Name) (ty body : ExprId) (bi : Lean.BinderInfo)
  | forallE (name : Ix.Name) (ty body : ExprId) (bi : Lean.BinderInfo)
  | letE (name : Ix.Name) (ty val body : ExprId) (nonDep : Bool)
  | lit (l : Lean.Literal)
  | mdata (data : Array (Ix.Name × Ix.DataValue)) (inner : ExprId)
  | proj (typeName : Ix.Name) (idx : Nat) (struct : ExprId)
  deriving Repr, Inhabited

def beqLevelIdList : List LevelId → List LevelId → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && beqLevelIdList as bs
  | _, _ => false

def beqLiteralPure : Lean.Literal → Lean.Literal → Bool
  | .natVal n1, .natVal n2 => Nat.beq n1 n2
  | .strVal s1, .strVal s2 => strBeqPure s1 s2
  | _, _ => false

def ExprNode.beq : ExprNode → ExprNode → Bool
  | .bvar i1, .bvar i2 => Nat.beq i1 i2
  | .fvar n1, .fvar n2 => Name.beqStruct n1 n2
  | .mvar n1, .mvar n2 => Name.beqStruct n1 n2
  | .sort u1, .sort u2 => u1 == u2
  | .const n1 us1, .const n2 us2 => Name.beqStruct n1 n2 && beqLevelIdList us1.toList us2.toList
  | .app f1 a1, .app f2 a2 => f1 == f2 && a1 == a2
  | .lam n1 t1 b1 bi1, .lam n2 t2 b2 bi2 =>
    Name.beqStruct n1 n2 && t1 == t2 && b1 == b2 && bi1 == bi2
  | .forallE n1 t1 b1 bi1, .forallE n2 t2 b2 bi2 =>
    Name.beqStruct n1 n2 && t1 == t2 && b1 == b2 && bi1 == bi2
  | .letE n1 t1 v1 b1 nd1, .letE n2 t2 v2 b2 nd2 =>
    Name.beqStruct n1 n2 && t1 == t2 && v1 == v2 && b1 == b2 && nd1 == nd2
  | .lit l1, .lit l2 => beqLiteralPure l1 l2
  | .mdata d1 e1, .mdata d2 e2 => e1 == e2 && Expr.beqMDataList d1.toList d2.toList
  | .proj tn1 i1 s1, .proj tn2 i2 s2 => Name.beqStruct tn1 tn2 && Nat.beq i1 i2 && s1 == s2
  | _, _ => false

instance : BEq ExprNode where
  beq := ExprNode.beq

/-! ## Generation-Stamped Direct-Mapped Traversal Memo (`GenMemo`) -/

/-- One slot of a generation-stamped direct-mapped traversal memo. -/
structure GenMemoSlot where
  key : UInt64 := 0
  gen : UInt32 := 0
  val : ExprId := ⟨0⟩
  deriving BEq, Repr, Inhabited

/-- Direct-mapped memo table stamped with a generation counter.
    Starting a new traversal (`nextGen`) takes O(1) without zeroing the table. -/
structure GenMemo where
  slots  : Array GenMemoSlot
  mask   : UInt64
  gen    : UInt32 := 1
  hits   : Nat := 0
  misses : Nat := 0
  deriving Repr

namespace GenMemo

/-- Allocate a power-of-two sized `GenMemo` with `2^log2Cap` slots (default 256). -/
def empty (log2Cap : Nat := 8) : GenMemo :=
  let cap := Nat.shiftLeft 1 log2Cap
  { slots := Array.replicate cap {}
    mask  := UInt64.ofNat (cap - 1)
    gen   := 1
    hits  := 0
    misses := 0 }

instance : Inhabited GenMemo where
  default := empty 8

@[inline] def slotIndex (m : GenMemo) (key : UInt64) : Nat :=
  let h : UInt64 := key * (0x9E3779B97F4A7C15 : UInt64)
  ((h ^^^ (h >>> 32)) &&& m.mask).toNat

/-- Begin a new traversal in O(1) by advancing the generation number.
    Only clears backing slots on rare 32-bit wraparound. -/
def nextGen (m : GenMemo) : GenMemo :=
  let g' := m.gen + 1
  if g' == 0 then
    { m with slots := Array.replicate m.slots.size {}, gen := 1 }
  else
    { m with gen := g' }

/-- Direct-mapped lookup for `key` at the current generation. -/
@[inline] def get? (m : GenMemo) (key : UInt64) : Option ExprId :=
  if m.slots.isEmpty then none
  else
    let idx := m.slotIndex key
    let slot := m.slots.getD idx {}
    if slot.gen == m.gen && slot.key == key then some slot.val else none

/-- Direct-mapped lookup that also updates `hits`/`misses` telemetry. -/
def probe (m : GenMemo) (key : UInt64) : Option ExprId × GenMemo :=
  match m.get? key with
  | some v => (some v, { m with hits := m.hits + 1 })
  | none   => (none, { m with misses := m.misses + 1 })

/-- Store `(key, val)` at the current generation. -/
def put (m : GenMemo) (key : UInt64) (val : ExprId) : GenMemo :=
  if m.slots.isEmpty then m
  else
    let idx := m.slotIndex key
    if idx < m.slots.size then
      { m with slots := m.slots.set! idx { key, gen := m.gen, val } }
    else m

/-- Pack `(ExprId, Nat)` traversal key into a collision-resistant 64-bit key. -/
@[inline] def packKey (id : ExprId) (arg : Nat) : UInt64 :=
  (id.raw.toUInt64 <<< 32) ||| (UInt64.ofNat arg &&& (0xFFFFFFFF : UInt64))

end GenMemo

/-! ## Deterministic Pure Hash-Consing Bucket Table -/

/-- Pure deterministic bucketed hash table mapping 64-bit hash → list of 32-bit IDs.
    Zero `WellFounded.fix`, zero `partial`, deterministic across all runtimes. -/
structure BucketTable where
  buckets : Array (List UInt32)
  mask    : UInt64
  count   : Nat := 0
  deriving Repr

namespace BucketTable

def empty (log2Cap : Nat := 8) : BucketTable :=
  let cap := Nat.shiftLeft 1 log2Cap
  { buckets := Array.replicate cap []
    mask    := UInt64.ofNat (cap - 1)
    count   := 0 }

instance : Inhabited BucketTable where
  default := empty 8

@[inline] def bucketIdx (t : BucketTable) (h : UInt64) : Nat :=
  ((h ^^^ (h >>> 32)) &&& t.mask).toNat

@[inline] def getBucket (t : BucketTable) (h : UInt64) : List UInt32 :=
  if t.buckets.isEmpty then [] else t.buckets.getD (t.bucketIdx h) []

def insertRaw (t : BucketTable) (h : UInt64) (id : UInt32) : BucketTable :=
  if t.buckets.isEmpty then t
  else
    let idx := t.bucketIdx h
    if idx < t.buckets.size then
      let cur := t.buckets.getD idx []
      { t with buckets := t.buckets.set! idx (id :: cur), count := t.count + 1 }
    else t

/-- Rehash all entries from old buckets into a doubled bucket array (structural on `Nat`). -/
def rehashList (hashOf : UInt32 → UInt64) (dst : BucketTable) : List UInt32 → BucketTable
  | [] => dst
  | id :: rest => rehashList hashOf (dst.insertRaw (hashOf id) id) rest

def rehashBucketsAux (hashOf : UInt32 → UInt64) (old : Array (List UInt32)) :
    Nat → Nat → BucketTable → BucketTable
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    let dst1 := rehashList hashOf dst (old.getD i [])
    rehashBucketsAux hashOf old rem (i + 1) dst1

def insert (hashOf : UInt32 → UInt64) (t : BucketTable) (h : UInt64) (id : UInt32) : BucketTable :=
  let t1 := t.insertRaw h id
  if t1.count > t1.buckets.size * 2 && t1.buckets.size < 65536 then
    let newCap := t1.buckets.size * 2
    let fresh : BucketTable := {
      buckets := Array.replicate newCap []
      mask    := UInt64.ofNat (newCap - 1)
      count   := 0
    }
    rehashBucketsAux hashOf t1.buckets t1.buckets.size 0 fresh
  else t1

end BucketTable

/-! ## Hash-Consed `TermArena` -/

/-- Pure hash-consed arena for universe levels (`LevelId`) and expressions (`ExprId`),
    with cached `LevelInfo` / `NodeInfo`, generation-stamped traversal memos, and telemetry. -/
structure TermArena where
  levels        : Array LevelNode := #[]
  levelInfos    : Array LevelInfo := #[]
  levelTable    : BucketTable := BucketTable.empty 7
  exprs         : Array ExprNode := #[]
  exprInfos     : Array NodeInfo := #[]
  exprTable     : BucketTable := BucketTable.empty 9
  /-- Generation-stamped direct-mapped memo for `instantiate` / `abstract` / `lift` / `subst`. -/
  travMemo      : GenMemo := GenMemo.empty 9
  internHits    : Nat := 0
  internMisses  : Nat := 0
  skipCount     : Nat := 0
  deriving Repr

namespace TermArena

def empty : TermArena := {}

instance : Inhabited TermArena where
  default := empty

@[inline] def numLevels (a : TermArena) : Nat := a.levels.size
@[inline] def numExprs  (a : TermArena) : Nat := a.exprs.size

@[inline] def getLevelNode (a : TermArena) (id : LevelId) : LevelNode :=
  a.levels.getD id.raw.toNat .zero

@[inline] def getLevelInfo (a : TermArena) (id : LevelId) : LevelInfo :=
  a.levelInfos.getD id.raw.toNat {}

@[inline] def getExprNode (a : TermArena) (id : ExprId) : ExprNode :=
  a.exprs.getD id.raw.toNat (.bvar 0)

@[inline] def getNodeInfo (a : TermArena) (id : ExprId) : NodeInfo :=
  a.exprInfos.getD id.raw.toNat {}

/-! ### Level Info & Hash-Consing -/

def computeLevelInfo (a : TermArena) : LevelNode → LevelInfo
  | .zero =>
    { hash := 0x0101010101010101, flags := 0, depth := 0 }
  | .succ x =>
    let ix := a.getLevelInfo x
    { hash  := mixHash64 0x0202020202020203 ix.hash
      flags := ix.flags
      depth := ix.depth + 1 }
  | .max x y =>
    let ix := a.getLevelInfo x
    let iy := a.getLevelInfo y
    { hash  := mixHash64 (mixHash64 0x0303030303030305 ix.hash) iy.hash
      flags := ix.flags ||| iy.flags
      depth := maxU32 ix.depth iy.depth + 1 }
  | .imax x y =>
    let ix := a.getLevelInfo x
    let iy := a.getLevelInfo y
    { hash  := mixHash64 (mixHash64 0x0404040404040407 ix.hash) iy.hash
      flags := ix.flags ||| iy.flags
      depth := maxU32 ix.depth iy.depth + 1 }
  | .param n =>
    { hash  := mixHash64 0x0505050505050509 (hashName64 n)
      flags := FLAG_HAS_LEVEL_PARAM
      depth := 0 }
  | .mvar n =>
    { hash  := mixHash64 0x060606060606060B (hashName64 n)
      flags := FLAG_HAS_LEVEL_MVAR
      depth := 0 }

def findLevelInBucket (a : TermArena) (target : LevelNode) (h : UInt64) : List UInt32 → Option LevelId
  | [] => none
  | rawId :: rest =>
    let id : LevelId := ⟨rawId⟩
    if (a.getLevelInfo id).hash == h && a.getLevelNode id == target then some id
    else findLevelInBucket a target h rest

/-- Intern a `LevelNode` into `a`, reusing an existing `LevelId` on structural hit. -/
def mkLevelNode (a : TermArena) (node : LevelNode) : LevelId × TermArena :=
  let info := a.computeLevelInfo node
  match findLevelInBucket a node info.hash (a.levelTable.getBucket info.hash) with
  | some id => (id, { a with internHits := a.internHits + 1 })
  | none =>
    let rawId := UInt32.ofNat a.levels.size
    let id : LevelId := ⟨rawId⟩
    let levels' := a.levels.push node
    let infos' := a.levelInfos.push info
    let table' := a.levelTable.insert (fun r => (infos'.getD r.toNat {}).hash) info.hash rawId
    (id, { a with
      levels := levels'
      levelInfos := infos'
      levelTable := table'
      internMisses := a.internMisses + 1 })

@[inline] def mkLevelZero (a : TermArena) : LevelId × TermArena := a.mkLevelNode .zero
@[inline] def mkLevelSucc (a : TermArena) (x : LevelId) : LevelId × TermArena := a.mkLevelNode (.succ x)
@[inline] def mkLevelMax (a : TermArena) (x y : LevelId) : LevelId × TermArena := a.mkLevelNode (.max x y)
@[inline] def mkLevelIMax (a : TermArena) (x y : LevelId) : LevelId × TermArena := a.mkLevelNode (.imax x y)
@[inline] def mkLevelParam (a : TermArena) (n : Ix.Name) : LevelId × TermArena := a.mkLevelNode (.param n)
@[inline] def mkLevelMVar (a : TermArena) (n : Ix.Name) : LevelId × TermArena := a.mkLevelNode (.mvar n)

/-! ### Expression `NodeInfo` & Hash-Consing -/

def levelListFlagsAndHash (a : TermArena) : List LevelId → UInt64 → UInt32 → UInt64 × UInt32
  | [], h, fl => (h, fl)
  | u :: us, h, fl =>
    let iu := a.getLevelInfo u
    levelListFlagsAndHash a us (mixHash64 h iu.hash) (fl ||| iu.flags)

def hashMDataList64 : List (Ix.Name × Ix.DataValue) → UInt64 → UInt64
  | [], acc => acc
  | (k, v) :: rest, acc =>
    hashMDataList64 rest (mixHash64 (mixHash64 acc (hashName64 k)) (hashDataValue64 v))

def computeNodeInfo (a : TermArena) : ExprNode → NodeInfo
  | .bvar idx =>
    { hash := mixHash64 0x1100000000000001 idx.toUInt64
      looseBVarRange := bvarLbr idx
      flags := 0 }
  | .fvar n =>
    { hash := mixHash64 0x1200000000000003 (hashName64 n)
      looseBVarRange := 0
      flags := FLAG_HAS_FVAR }
  | .mvar n =>
    { hash := mixHash64 0x1300000000000005 (hashName64 n)
      looseBVarRange := 0
      flags := FLAG_HAS_EXPR_MVAR }
  | .sort u =>
    let iu := a.getLevelInfo u
    { hash := mixHash64 0x1400000000000007 iu.hash
      looseBVarRange := 0
      flags := iu.flags }
  | .const n us =>
    let (uh, ufl) := levelListFlagsAndHash a us.toList (mixHash64 0x1500000000000009 (hashName64 n)) 0
    { hash := uh
      looseBVarRange := 0
      flags := ufl }
  | .app f arg =>
    let ifn := a.getNodeInfo f
    let iarg := a.getNodeInfo arg
    { hash := mixHash64 (mixHash64 0x160000000000000B ifn.hash) iarg.hash
      looseBVarRange := maxU32 ifn.looseBVarRange iarg.looseBVarRange
      flags := ifn.flags ||| iarg.flags }
  | .lam n ty body bi =>
    let ity := a.getNodeInfo ty
    let ib := a.getNodeInfo body
    let h := mixHash64 (mixHash64 (mixHash64 0x170000000000000D (hashName64 n)) (hashBinderInfo64 bi))
                       (mixHash64 ity.hash ib.hash)
    { hash := h
      looseBVarRange := maxU32 ity.looseBVarRange (decLbr ib.looseBVarRange)
      flags := ity.flags ||| ib.flags }
  | .forallE n ty body bi =>
    let ity := a.getNodeInfo ty
    let ib := a.getNodeInfo body
    let h := mixHash64 (mixHash64 (mixHash64 0x180000000000000F (hashName64 n)) (hashBinderInfo64 bi))
                       (mixHash64 ity.hash ib.hash)
    { hash := h
      looseBVarRange := maxU32 ity.looseBVarRange (decLbr ib.looseBVarRange)
      flags := ity.flags ||| ib.flags }
  | .letE n ty val body nd =>
    let ity := a.getNodeInfo ty
    let iv := a.getNodeInfo val
    let ib := a.getNodeInfo body
    let h := mixHash64 (mixHash64 (mixHash64 0x1900000000000011 (hashName64 n)) (if nd then 1 else 0))
                       (mixHash64 (mixHash64 ity.hash iv.hash) ib.hash)
    { hash := h
      looseBVarRange := maxU32 (maxU32 ity.looseBVarRange iv.looseBVarRange) (decLbr ib.looseBVarRange)
      flags := ity.flags ||| iv.flags ||| ib.flags ||| FLAG_HAS_LET }
  | .lit (.natVal n) =>
    { hash := mixHash64 0x1A00000000000013 n.toUInt64
      looseBVarRange := 0
      flags := 0 }
  | .lit (.strVal s) =>
    { hash := mixHash64 0x1B00000000000015 (hashString64 s)
      looseBVarRange := 0
      flags := 0 }
  | .mdata d inner =>
    let ii := a.getNodeInfo inner
    { hash := mixHash64 (hashMDataList64 d.toList 0x1C00000000000017) ii.hash
      looseBVarRange := ii.looseBVarRange
      flags := ii.flags ||| FLAG_HAS_MDATA }
  | .proj tn idx s =>
    let is_ := a.getNodeInfo s
    { hash := mixHash64 (mixHash64 (mixHash64 0x1D00000000000019 (hashName64 tn)) idx.toUInt64) is_.hash
      looseBVarRange := is_.looseBVarRange
      flags := is_.flags ||| FLAG_HAS_PROJ }

def findExprInBucket (a : TermArena) (target : ExprNode) (h : UInt64) : List UInt32 → Option ExprId
  | [] => none
  | rawId :: rest =>
    let id : ExprId := ⟨rawId⟩
    if (a.getNodeInfo id).hash == h && a.getExprNode id == target then some id
    else findExprInBucket a target h rest

/-- Intern an `ExprNode` into `a`, returning the canonical `ExprId` (deduplicated via hash-consing). -/
def mkExprNode (a : TermArena) (node : ExprNode) : ExprId × TermArena :=
  let info := a.computeNodeInfo node
  match findExprInBucket a node info.hash (a.exprTable.getBucket info.hash) with
  | some id => (id, { a with internHits := a.internHits + 1 })
  | none =>
    let rawId := UInt32.ofNat a.exprs.size
    let id : ExprId := ⟨rawId⟩
    let exprs' := a.exprs.push node
    let infos' := a.exprInfos.push info
    let table' := a.exprTable.insert (fun r => (infos'.getD r.toNat {}).hash) info.hash rawId
    (id, { a with
      exprs := exprs'
      exprInfos := infos'
      exprTable := table'
      internMisses := a.internMisses + 1 })

@[inline] def mkBVar (a : TermArena) (idx : Nat) : ExprId × TermArena := a.mkExprNode (.bvar idx)
@[inline] def mkFVar (a : TermArena) (n : Ix.Name) : ExprId × TermArena := a.mkExprNode (.fvar n)
@[inline] def mkMVar (a : TermArena) (n : Ix.Name) : ExprId × TermArena := a.mkExprNode (.mvar n)
@[inline] def mkSort (a : TermArena) (u : LevelId) : ExprId × TermArena := a.mkExprNode (.sort u)
@[inline] def mkConst (a : TermArena) (n : Ix.Name) (us : Array LevelId := #[]) : ExprId × TermArena := a.mkExprNode (.const n us)
@[inline] def mkApp (a : TermArena) (f arg : ExprId) : ExprId × TermArena := a.mkExprNode (.app f arg)
@[inline] def mkLam (a : TermArena) (n : Ix.Name) (ty body : ExprId) (bi : Lean.BinderInfo := .default) : ExprId × TermArena :=
  a.mkExprNode (.lam n ty body bi)
@[inline] def mkForallE (a : TermArena) (n : Ix.Name) (ty body : ExprId) (bi : Lean.BinderInfo := .default) : ExprId × TermArena :=
  a.mkExprNode (.forallE n ty body bi)
@[inline] def mkLetE (a : TermArena) (n : Ix.Name) (ty val body : ExprId) (nd : Bool := false) : ExprId × TermArena :=
  a.mkExprNode (.letE n ty val body nd)
@[inline] def mkLit (a : TermArena) (l : Lean.Literal) : ExprId × TermArena := a.mkExprNode (.lit l)
@[inline] def mkMData (a : TermArena) (d : Array (Ix.Name × Ix.DataValue)) (inner : ExprId) : ExprId × TermArena :=
  a.mkExprNode (.mdata d inner)
@[inline] def mkProj (a : TermArena) (tn : Ix.Name) (idx : Nat) (s : ExprId) : ExprId × TermArena :=
  a.mkExprNode (.proj tn idx s)

def mkAppList (a : TermArena) (f : ExprId) : List ExprId → ExprId × TermArena
  | [] => (f, a)
  | arg :: rest =>
    let (f1, a1) := a.mkApp f arg
    mkAppList a1 f1 rest

@[inline] def mkAppN (a : TermArena) (f : ExprId) (args : Array ExprId) : ExprId × TermArena :=
  mkAppList a f args.toList

/-- Strip outer `.mdata` nodes (bounded by `fuel` for total termination). -/
def stripMData (a : TermArena) : Nat → ExprId → ExprId
  | 0, id => id
  | fuel + 1, id =>
    if !(a.getNodeInfo id).hasMData then id
    else match a.getExprNode id with
      | .mdata _ inner => a.stripMData fuel inner
      | _ => id

/-- Decompose `f a₁ ... aₙ` into `(f, #[a₁, ..., aₙ])`, stripping `.mdata` on spine nodes. -/
def getAppFnArgsAux (a : TermArena) : Nat → ExprId → List ExprId → ExprId × Array ExprId
  | 0, id, acc => (id, Array.mk acc)
  | fuel + 1, id, acc =>
    match a.getExprNode id with
    | .mdata _ inner => a.getAppFnArgsAux fuel inner acc
    | .app f arg => a.getAppFnArgsAux fuel f (arg :: acc)
    | _ => (id, Array.mk acc)

def getAppFnArgs (a : TermArena) (id : ExprId) (fuel : Nat := 1024) : ExprId × Array ExprId :=
  a.getAppFnArgsAux fuel id []

def getAppFn (a : TermArena) (id : ExprId) (fuel : Nat := 1024) : ExprId :=
  (a.getAppFnArgs id fuel).1

/-! ### Bijective Round-Trip Adapters (`Ix.Level` / `Ix.Expr` ↔ `TermArena`) -/

/-- Intern an `Ix.Level` into `TermArena` (structurally recursive on `Ix.Level`). -/
def internLevel (a : TermArena) : Ix.Level → LevelId × TermArena
  | .zero _     => a.mkLevelZero
  | .succ x _   =>
    let (xId, a1) := a.internLevel x
    a1.mkLevelSucc xId
  | .max x y _  =>
    let (xId, a1) := a.internLevel x
    let (yId, a2) := a1.internLevel y
    a2.mkLevelMax xId yId
  | .imax x y _ =>
    let (xId, a1) := a.internLevel x
    let (yId, a2) := a1.internLevel y
    a2.mkLevelIMax xId yId
  | .param n _  => a.mkLevelParam n
  | .mvar n _   => a.mkLevelMVar n

def internLevelList (a : TermArena) : List Ix.Level → List LevelId → Array LevelId × TermArena
  | [], revAcc => (Array.mk revAcc.reverse, a)
  | u :: us, revAcc =>
    let (uId, a1) := a.internLevel u
    internLevelList a1 us (uId :: revAcc)

/-- Intern an `Ix.Expr` into `TermArena` (structurally recursive on `Ix.Expr`). -/
def internExpr (a : TermArena) : Ix.Expr → ExprId × TermArena
  | .bvar i _ => a.mkBVar i
  | .fvar n _ => a.mkFVar n
  | .mvar n _ => a.mkMVar n
  | .sort u _ =>
    let (uId, a1) := a.internLevel u
    a1.mkSort uId
  | .const n us _ =>
    let (uIds, a1) := internLevelList a us.toList []
    a1.mkConst n uIds
  | .app f arg _ =>
    let (fId, a1) := a.internExpr f
    let (argId, a2) := a1.internExpr arg
    a2.mkApp fId argId
  | .lam n ty body bi _ =>
    let (tyId, a1) := a.internExpr ty
    let (bodyId, a2) := a1.internExpr body
    a2.mkLam n tyId bodyId bi
  | .forallE n ty body bi _ =>
    let (tyId, a1) := a.internExpr ty
    let (bodyId, a2) := a1.internExpr body
    a2.mkForallE n tyId bodyId bi
  | .letE n ty val body nd _ =>
    let (tyId, a1) := a.internExpr ty
    let (valId, a2) := a1.internExpr val
    let (bodyId, a3) := a2.internExpr body
    a3.mkLetE n tyId valId bodyId nd
  | .lit l _ => a.mkLit l
  | .mdata d inner _ =>
    let (innerId, a1) := a.internExpr inner
    a1.mkMData d innerId
  | .proj tn idx s _ =>
    let (sId, a1) := a.internExpr s
    a1.mkProj tn idx sId

/-- Export a `LevelId` back to a pure `Ix.Level` (fuel-bounded structural recursion). -/
def exportLevel (a : TermArena) : Nat → LevelId → Ix.Level
  | 0, _ => Level.mkZero
  | fuel + 1, id =>
    match a.getLevelNode id with
    | .zero      => Level.mkZero
    | .succ x    => Level.mkSucc (a.exportLevel fuel x)
    | .max x y   => Level.mkMax (a.exportLevel fuel x) (a.exportLevel fuel y)
    | .imax x y  => Level.mkIMax (a.exportLevel fuel x) (a.exportLevel fuel y)
    | .param n   => Level.mkParam n
    | .mvar n    => Level.mkMVar n

def exportLevelList (a : TermArena) (fuel : Nat) : List LevelId → List Ix.Level
  | [] => []
  | u :: us => a.exportLevel fuel u :: a.exportLevelList fuel us

/-- Export an `ExprId` back to a pure `Ix.Expr` (fuel-bounded structural recursion). -/
def exportExpr (a : TermArena) : Nat → ExprId → Ix.Expr
  | 0, _ => Expr.mkBVar 0
  | fuel + 1, id =>
    match a.getExprNode id with
    | .bvar i             => Expr.mkBVar i
    | .fvar n             => Expr.mkFVar n
    | .mvar n             => Expr.mkMVar n
    | .sort u             => Expr.mkSort (a.exportLevel fuel u)
    | .const n us         => Expr.mkConst n (Array.mk (a.exportLevelList fuel us.toList))
    | .app f arg          => Expr.mkApp (a.exportExpr fuel f) (a.exportExpr fuel arg)
    | .lam n ty b bi      => Expr.mkLam n (a.exportExpr fuel ty) (a.exportExpr fuel b) bi
    | .forallE n ty b bi  => Expr.mkForallE n (a.exportExpr fuel ty) (a.exportExpr fuel b) bi
    | .letE n ty v b nd   => Expr.mkLetE n (a.exportExpr fuel ty) (a.exportExpr fuel v) (a.exportExpr fuel b) nd
    | .lit l              => Expr.mkLit l
    | .mdata d inner      => Expr.mkMData d (a.exportExpr fuel inner)
    | .proj tn idx s      => Expr.mkProj tn idx (a.exportExpr fuel s)

/-! ### O(1) Guarded Predicates -/

/-- Check whether `fvarId` occurs in `id`, skipping any subterm with `hasFVar = false` in O(1). -/
def containsFVar (a : TermArena) (fvarId : Ix.Name) : Nat → ExprId → Bool
  | 0, _ => false
  | fuel + 1, id =>
    if !(a.getNodeInfo id).hasFVar then false
    else match a.getExprNode id with
      | .fvar n => Name.beqStruct n fvarId
      | .app f arg => a.containsFVar fvarId fuel f || a.containsFVar fvarId fuel arg
      | .lam _ ty b _ => a.containsFVar fvarId fuel ty || a.containsFVar fvarId fuel b
      | .forallE _ ty b _ => a.containsFVar fvarId fuel ty || a.containsFVar fvarId fuel b
      | .letE _ ty v b _ =>
        a.containsFVar fvarId fuel ty || a.containsFVar fvarId fuel v || a.containsFVar fvarId fuel b
      | .proj _ _ s => a.containsFVar fvarId fuel s
      | .mdata _ x => a.containsFVar fvarId fuel x
      | _ => false

/-- Check whether `mvarId` occurs in `id`, skipping any subterm with `hasExprMVar = false` in O(1). -/
def occursCheckMVar (a : TermArena) (mvarId : Ix.Name) : Nat → ExprId → Bool
  | 0, _ => false
  | fuel + 1, id =>
    if !(a.getNodeInfo id).hasExprMVar then false
    else match a.getExprNode id with
      | .mvar n => Name.beqStruct n mvarId
      | .app f arg => a.occursCheckMVar mvarId fuel f || a.occursCheckMVar mvarId fuel arg
      | .lam _ ty b _ => a.occursCheckMVar mvarId fuel ty || a.occursCheckMVar mvarId fuel b
      | .forallE _ ty b _ => a.occursCheckMVar mvarId fuel ty || a.occursCheckMVar mvarId fuel b
      | .letE _ ty v b _ =>
        a.occursCheckMVar mvarId fuel ty || a.occursCheckMVar mvarId fuel v || a.occursCheckMVar mvarId fuel b
      | .proj _ _ s => a.occursCheckMVar mvarId fuel s
      | .mdata _ x => a.occursCheckMVar mvarId fuel x
      | _ => false

/-! ### Generation-Stamped Memoized Traversals (with O(1) Closed-Subterm Skipping!) -/

/-- Lift loose `.bvar i` (`i ≥ cutoff`) by `delta`, skipping closed subterms (`lbr ≤ cutoff`) in O(1)
    and memoizing visited DAG nodes in `travMemo` stamped by generation. -/
def liftLooseBVarsAux (delta : Nat) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, cutoff =>
    let info := a.getNodeInfo id
    if !info.hasLooseBVarsAt cutoff then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id cutoff
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.ble cutoff i then a0.mkBVar (i + delta) else (id, a0)
          | .app f arg =>
            let (f', a1) := liftLooseBVarsAux delta fuel a0 f cutoff
            let (arg', a2) := liftLooseBVarsAux delta fuel a1 arg cutoff
            if f' == f && arg' == arg then (id, a2) else a2.mkApp f' arg'
          | .lam n ty b bi =>
            let (ty', a1) := liftLooseBVarsAux delta fuel a0 ty cutoff
            let (b', a2) := liftLooseBVarsAux delta fuel a1 b (cutoff + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := liftLooseBVarsAux delta fuel a0 ty cutoff
            let (b', a2) := liftLooseBVarsAux delta fuel a1 b (cutoff + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := liftLooseBVarsAux delta fuel a0 ty cutoff
            let (v', a2) := liftLooseBVarsAux delta fuel a1 v cutoff
            let (b', a3) := liftLooseBVarsAux delta fuel a2 b (cutoff + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := liftLooseBVarsAux delta fuel a0 s cutoff
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := liftLooseBVarsAux delta fuel a0 x cutoff
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def liftLooseBVars (a : TermArena) (id : ExprId) (delta : Nat) (cutoff : Nat := 0)
    (fuel : Nat := 2048) : ExprId × TermArena :=
  if Nat.beq delta 0 || !(a.getNodeInfo id).hasLooseBVarsAt cutoff then
    (id, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    liftLooseBVarsAux delta fuel a0 id cutoff

/-- Lower loose `.bvar i` (`i ≥ cutoff`) by `delta`, skipping closed subterms in O(1). -/
def lowerLooseBVarsAux (delta : Nat) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, cutoff =>
    let info := a.getNodeInfo id
    if !info.hasLooseBVarsAt cutoff then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id cutoff
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.ble cutoff i then a0.mkBVar (i - delta) else (id, a0)
          | .app f arg =>
            let (f', a1) := lowerLooseBVarsAux delta fuel a0 f cutoff
            let (arg', a2) := lowerLooseBVarsAux delta fuel a1 arg cutoff
            if f' == f && arg' == arg then (id, a2) else a2.mkApp f' arg'
          | .lam n ty b bi =>
            let (ty', a1) := lowerLooseBVarsAux delta fuel a0 ty cutoff
            let (b', a2) := lowerLooseBVarsAux delta fuel a1 b (cutoff + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := lowerLooseBVarsAux delta fuel a0 ty cutoff
            let (b', a2) := lowerLooseBVarsAux delta fuel a1 b (cutoff + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := lowerLooseBVarsAux delta fuel a0 ty cutoff
            let (v', a2) := lowerLooseBVarsAux delta fuel a1 v cutoff
            let (b', a3) := lowerLooseBVarsAux delta fuel a2 b (cutoff + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := lowerLooseBVarsAux delta fuel a0 s cutoff
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := lowerLooseBVarsAux delta fuel a0 x cutoff
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def lowerLooseBVars (a : TermArena) (id : ExprId) (delta : Nat) (cutoff : Nat := 0)
    (fuel : Nat := 2048) : ExprId × TermArena :=
  if Nat.beq delta 0 || !(a.getNodeInfo id).hasLooseBVarsAt cutoff then
    (id, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    lowerLooseBVarsAux delta fuel a0 id cutoff

/-- Pure lift without disturbing the outer `travMemo` generation (used inside `instantiate` when
    substituting a non-closed argument under binders). -/
def liftLooseBVarsNoMemo (delta : Nat) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, cutoff =>
    if !(a.getNodeInfo id).hasLooseBVarsAt cutoff then
      (id, { a with skipCount := a.skipCount + 1 })
    else match a.getExprNode id with
      | .bvar i => if Nat.ble cutoff i then a.mkBVar (i + delta) else (id, a)
      | .app f arg =>
        let (f', a1) := liftLooseBVarsNoMemo delta fuel a f cutoff
        let (arg', a2) := liftLooseBVarsNoMemo delta fuel a1 arg cutoff
        if f' == f && arg' == arg then (id, a2) else a2.mkApp f' arg'
      | .lam n ty b bi =>
        let (ty', a1) := liftLooseBVarsNoMemo delta fuel a ty cutoff
        let (b', a2) := liftLooseBVarsNoMemo delta fuel a1 b (cutoff + 1)
        if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
      | .forallE n ty b bi =>
        let (ty', a1) := liftLooseBVarsNoMemo delta fuel a ty cutoff
        let (b', a2) := liftLooseBVarsNoMemo delta fuel a1 b (cutoff + 1)
        if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
      | .letE n ty v b nd =>
        let (ty', a1) := liftLooseBVarsNoMemo delta fuel a ty cutoff
        let (v', a2) := liftLooseBVarsNoMemo delta fuel a1 v cutoff
        let (b', a3) := liftLooseBVarsNoMemo delta fuel a2 b (cutoff + 1)
        if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
      | .proj tn idx s =>
        let (s', a1) := liftLooseBVarsNoMemo delta fuel a s cutoff
        if s' == s then (id, a1) else a1.mkProj tn idx s'
      | .mdata d x =>
        let (x', a1) := liftLooseBVarsNoMemo delta fuel a x cutoff
        if x' == x then (id, a1) else a1.mkMData d x'
      | _ => (id, a)

/-- Substitute `arg` for loose `.bvar depth` in `id`, skipping closed subterms in O(1)
    and memoizing visited nodes via `GenMemo`. -/
def instantiate1Aux (arg : ExprId) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, depth =>
    let info := a.getNodeInfo id
    if !info.hasLooseBVarsAt depth then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id depth
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.beq i depth then
              if Nat.beq depth 0 || !(a0.getNodeInfo arg).hasLooseBVars then (arg, a0)
              else liftLooseBVarsNoMemo depth fuel a0 arg 0
            else if Nat.ble (depth + 1) i then
              a0.mkBVar (i - 1)
            else (id, a0)
          | .app f x =>
            let (f', a1) := instantiate1Aux arg fuel a0 f depth
            let (x', a2) := instantiate1Aux arg fuel a1 x depth
            if f' == f && x' == x then (id, a2) else a2.mkApp f' x'
          | .lam n ty b bi =>
            let (ty', a1) := instantiate1Aux arg fuel a0 ty depth
            let (b', a2) := instantiate1Aux arg fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := instantiate1Aux arg fuel a0 ty depth
            let (b', a2) := instantiate1Aux arg fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := instantiate1Aux arg fuel a0 ty depth
            let (v', a2) := instantiate1Aux arg fuel a1 v depth
            let (b', a3) := instantiate1Aux arg fuel a2 b (depth + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := instantiate1Aux arg fuel a0 s depth
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := instantiate1Aux arg fuel a0 x depth
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

/-- Substitute `arg` for `bvar 0` in `body` (O(1) skip when `body` is closed). -/
def instantiate1 (a : TermArena) (body arg : ExprId) (fuel : Nat := 2048) : ExprId × TermArena :=
  if !(a.getNodeInfo body).hasLooseBVars then
    (body, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    instantiate1Aux arg fuel a0 body 0

/-- Simultaneous substitution of `args` (`args[0]` for `bvar depth`, `args[1]` for `bvar (depth + 1)`, ...)
    with O(1) closed-subterm skipping and generation-stamped memoization. -/
def instantiateRevAux (args : Array ExprId) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, depth =>
    let info := a.getNodeInfo id
    if !info.hasLooseBVarsAt depth then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id depth
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.ble depth i then
              let idx := i - depth
              if idx < args.size then
                let sub := args.getD idx id
                if Nat.beq depth 0 || !(a0.getNodeInfo sub).hasLooseBVars then (sub, a0)
                else liftLooseBVarsNoMemo depth fuel a0 sub 0
              else
                a0.mkBVar (i - args.size)
            else (id, a0)
          | .app f x =>
            let (f', a1) := instantiateRevAux args fuel a0 f depth
            let (x', a2) := instantiateRevAux args fuel a1 x depth
            if f' == f && x' == x then (id, a2) else a2.mkApp f' x'
          | .lam n ty b bi =>
            let (ty', a1) := instantiateRevAux args fuel a0 ty depth
            let (b', a2) := instantiateRevAux args fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := instantiateRevAux args fuel a0 ty depth
            let (b', a2) := instantiateRevAux args fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := instantiateRevAux args fuel a0 ty depth
            let (v', a2) := instantiateRevAux args fuel a1 v depth
            let (b', a3) := instantiateRevAux args fuel a2 b (depth + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := instantiateRevAux args fuel a0 s depth
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := instantiateRevAux args fuel a0 x depth
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def instantiateRev (a : TermArena) (body : ExprId) (args : Array ExprId) (fuel : Nat := 2048) :
    ExprId × TermArena :=
  if args.isEmpty || !(a.getNodeInfo body).hasLooseBVars then
    (body, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    instantiateRevAux args fuel a0 body 0

/-- Replace free variable `fvarId` with `bvar depth` (lifting loose `bvar ≥ depth` by 1).
    Skips any subterm with `!hasFVar && !hasLooseBVarsAt depth` in O(1)! -/
def abstractFVarAux (fvarId : Ix.Name) : Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, depth =>
    let info := a.getNodeInfo id
    if !info.hasFVar && !info.hasLooseBVarsAt depth then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id depth
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.ble depth i then a0.mkBVar (i + 1) else (id, a0)
          | .fvar n =>
            if Name.beqStruct n fvarId then a0.mkBVar depth else (id, a0)
          | .app f x =>
            let (f', a1) := abstractFVarAux fvarId fuel a0 f depth
            let (x', a2) := abstractFVarAux fvarId fuel a1 x depth
            if f' == f && x' == x then (id, a2) else a2.mkApp f' x'
          | .lam n ty b bi =>
            let (ty', a1) := abstractFVarAux fvarId fuel a0 ty depth
            let (b', a2) := abstractFVarAux fvarId fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := abstractFVarAux fvarId fuel a0 ty depth
            let (b', a2) := abstractFVarAux fvarId fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := abstractFVarAux fvarId fuel a0 ty depth
            let (v', a2) := abstractFVarAux fvarId fuel a1 v depth
            let (b', a3) := abstractFVarAux fvarId fuel a2 b (depth + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := abstractFVarAux fvarId fuel a0 s depth
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := abstractFVarAux fvarId fuel a0 x depth
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def abstractFVar (a : TermArena) (fvarId : Ix.Name) (body : ExprId) (fuel : Nat := 2048) :
    ExprId × TermArena :=
  let info := a.getNodeInfo body
  if !info.hasFVar && !info.hasLooseBVars then
    (body, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    abstractFVarAux fvarId fuel a0 body 0

/-- Simultaneously abstract a reversed list of FVars `[f_{k-1}, ..., f_0]` (where `f_{k-1}` maps to
    `bvar depth` and `f_0` maps to `bvar (depth + k - 1)`), with O(1) skipping & `GenMemo`. -/
def abstractFVarsRevAux (revFVars : List Ix.Name) (k : Nat) :
    Nat → TermArena → ExprId → Nat → ExprId × TermArena
  | 0, a, id, _ => (id, a)
  | fuel + 1, a, id, depth =>
    let info := a.getNodeInfo id
    if !info.hasFVar && !info.hasLooseBVarsAt depth then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id depth
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .bvar i =>
            if Nat.ble depth i then a0.mkBVar (i + k) else (id, a0)
          | .fvar n =>
            match findNameIdx? revFVars n 0 with
            | some idx => a0.mkBVar (depth + idx)
            | none     => (id, a0)
          | .app f x =>
            let (f', a1) := abstractFVarsRevAux revFVars k fuel a0 f depth
            let (x', a2) := abstractFVarsRevAux revFVars k fuel a1 x depth
            if f' == f && x' == x then (id, a2) else a2.mkApp f' x'
          | .lam n ty b bi =>
            let (ty', a1) := abstractFVarsRevAux revFVars k fuel a0 ty depth
            let (b', a2) := abstractFVarsRevAux revFVars k fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := abstractFVarsRevAux revFVars k fuel a0 ty depth
            let (b', a2) := abstractFVarsRevAux revFVars k fuel a1 b (depth + 1)
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := abstractFVarsRevAux revFVars k fuel a0 ty depth
            let (v', a2) := abstractFVarsRevAux revFVars k fuel a1 v depth
            let (b', a3) := abstractFVarsRevAux revFVars k fuel a2 b (depth + 1)
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := abstractFVarsRevAux revFVars k fuel a0 s depth
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := abstractFVarsRevAux revFVars k fuel a0 x depth
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def abstractFVarsRev (a : TermArena) (revFVars : List Ix.Name) (body : ExprId) (fuel : Nat := 2048) :
    ExprId × TermArena :=
  let k := revFVars.length
  let info := a.getNodeInfo body
  if Nat.beq k 0 || (!info.hasFVar && !info.hasLooseBVars) then
    (body, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    abstractFVarsRevAux revFVars k fuel a0 body 0

/-! ### Universe Parameter Substitution on Arena IDs -/

def lookupLevelIdParam : List Ix.Name → List LevelId → Ix.Name → Option LevelId
  | p :: ps, v :: vs, target =>
    if Name.beqStruct p target then some v else lookupLevelIdParam ps vs target
  | _, _, _ => none

def substLevelParamsLevelAux (ps : List Ix.Name) (vs : List LevelId) :
    Nat → TermArena → LevelId → LevelId × TermArena
  | 0, a, u => (u, a)
  | fuel + 1, a, u =>
    if !(a.getLevelInfo u).hasParam then (u, a)
    else match a.getLevelNode u with
      | .param n =>
        match lookupLevelIdParam ps vs n with
        | some v => (v, a)
        | none   => (u, a)
      | .succ x =>
        let (x', a1) := substLevelParamsLevelAux ps vs fuel a x
        if x' == x then (u, a1) else a1.mkLevelSucc x'
      | .max x y =>
        let (x', a1) := substLevelParamsLevelAux ps vs fuel a x
        let (y', a2) := substLevelParamsLevelAux ps vs fuel a1 y
        if x' == x && y' == y then (u, a2) else a2.mkLevelMax x' y'
      | .imax x y =>
        let (x', a1) := substLevelParamsLevelAux ps vs fuel a x
        let (y', a2) := substLevelParamsLevelAux ps vs fuel a1 y
        if x' == x && y' == y then (u, a2) else a2.mkLevelIMax x' y'
      | _ => (u, a)

def substLevelIdList (ps : List Ix.Name) (vs : List LevelId) (fuel : Nat) (a : TermArena) :
    List LevelId → List LevelId → Array LevelId × TermArena
  | [], revAcc => (Array.mk revAcc.reverse, a)
  | u :: us, revAcc =>
    let (u', a1) := substLevelParamsLevelAux ps vs fuel a u
    substLevelIdList ps vs fuel a1 us (u' :: revAcc)

/-- Substitute universe parameter names `ps` with `vs` in `id`, skipping subterms without
    `FLAG_HAS_LEVEL_PARAM` in O(1) and memoizing visited nodes via `GenMemo`. -/
def substLevelParamsAux (ps : List Ix.Name) (vs : List LevelId) :
    Nat → TermArena → ExprId → ExprId × TermArena
  | 0, a, id => (id, a)
  | fuel + 1, a, id =>
    if !(a.getNodeInfo id).hasLevelParam then
      (id, { a with skipCount := a.skipCount + 1 })
    else
      let key := GenMemo.packKey id 0
      let (hit?, memo1) := a.travMemo.probe key
      let a0 := { a with travMemo := memo1 }
      match hit? with
      | some cached => (cached, a0)
      | none =>
        let (res, a1) := match a0.getExprNode id with
          | .sort u =>
            let (u', a1) := substLevelParamsLevelAux ps vs fuel a0 u
            if u' == u then (id, a1) else a1.mkSort u'
          | .const n us =>
            let (us', a1) := substLevelIdList ps vs fuel a0 us.toList []
            a1.mkConst n us'
          | .app f x =>
            let (f', a1) := substLevelParamsAux ps vs fuel a0 f
            let (x', a2) := substLevelParamsAux ps vs fuel a1 x
            if f' == f && x' == x then (id, a2) else a2.mkApp f' x'
          | .lam n ty b bi =>
            let (ty', a1) := substLevelParamsAux ps vs fuel a0 ty
            let (b', a2) := substLevelParamsAux ps vs fuel a1 b
            if ty' == ty && b' == b then (id, a2) else a2.mkLam n ty' b' bi
          | .forallE n ty b bi =>
            let (ty', a1) := substLevelParamsAux ps vs fuel a0 ty
            let (b', a2) := substLevelParamsAux ps vs fuel a1 b
            if ty' == ty && b' == b then (id, a2) else a2.mkForallE n ty' b' bi
          | .letE n ty v b nd =>
            let (ty', a1) := substLevelParamsAux ps vs fuel a0 ty
            let (v', a2) := substLevelParamsAux ps vs fuel a1 v
            let (b', a3) := substLevelParamsAux ps vs fuel a2 b
            if ty' == ty && v' == v && b' == b then (id, a3) else a3.mkLetE n ty' v' b' nd
          | .proj tn idx s =>
            let (s', a1) := substLevelParamsAux ps vs fuel a0 s
            if s' == s then (id, a1) else a1.mkProj tn idx s'
          | .mdata d x =>
            let (x', a1) := substLevelParamsAux ps vs fuel a0 x
            if x' == x then (id, a1) else a1.mkMData d x'
          | _ => (id, a0)
        (res, { a1 with travMemo := a1.travMemo.put key res })

def substLevelParams (a : TermArena) (ps : Array Ix.Name) (vs : Array LevelId) (id : ExprId)
    (fuel : Nat := 2048) : ExprId × TermArena :=
  if ps.isEmpty || vs.isEmpty || !(a.getNodeInfo id).hasLevelParam then
    (id, { a with skipCount := a.skipCount + 1 })
  else
    let a0 := { a with travMemo := a.travMemo.nextGen }
    substLevelParamsAux ps.toList vs.toList fuel a0 id

end TermArena

end Ix.Frontend.Elab.Meta
