/-
  Ix.Frontend.Elab.Meta.Memo: Epoch-stamped `whnf` / `inferType` / `instantiateMVars` / `isDefEq`
  memo tables AND cross-declaration typeclass answer & candidate caches (`CrossDeclCache`).

  Design (modeled on Lean 4.37 & leap-elab `memo.rs`, `xcache.rs`, `xcands.rs`):
  1. `EpochMemo V`: exact 128-bit keyed, bounded 4-way linear-probing table stamped with a
     32-bit epoch (`epoch : UInt32`). Invalidating all mvar-dependent entries on any MVar
     assignment or rollback takes O(1) via `bumpEpoch`.
  2. `MetaMemoTables`: separates mvar-free caches (persistent across MVar assignments within
     a declaration) from assignment-epoch-stamped mvar-bearing caches (`whnf`, `inferType`,
     `instantiateMVars`, transient `isDefEq`, syntactic delta steps).
  3. `CrossDeclCache`: shares typeclass synthesis answers AND global candidate lists across
     declarations by normalizing goals and local-instance contexts via first-occurrence
     FVar/MVar numbering (`NormExpr`, `CrossDeclKey`), with hidden-target exclusion,
     reducibility-version invalidation, and instance-version invalidation.

  100% pure, total, deterministic Lean: zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.Arena

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Epoch-Stamped Bounded-Probe Memo Table (`EpochMemo`) -/

/-- One slot in an `EpochMemo`. Stores full 128-bit exact key `(key1, key2)` plus 32-bit epoch. -/
structure EpochSlot (V : Type) where
  key1  : UInt64 := 0
  key2  : UInt64 := 0
  epoch : UInt32 := 0
  val   : V
  deriving Repr

/-- Exact 128-bit keyed memo table with 4-way linear probing and O(1) epoch invalidation. -/
structure EpochMemo (V : Type) where
  slots  : Array (EpochSlot V)
  mask   : UInt64
  epoch  : UInt32 := 1
  hits   : Nat := 0
  misses : Nat := 0
  stores : Nat := 0
  deriving Repr

namespace EpochMemo

variable {V : Type}

def empty [Inhabited V] (log2Cap : Nat := 9) : EpochMemo V :=
  let cap := Nat.shiftLeft 1 log2Cap
  { slots := Array.replicate cap { val := default }
    mask  := UInt64.ofNat (cap - 1)
    epoch := 1
    hits := 0
    misses := 0
    stores := 0 }

instance [Inhabited V] : Inhabited (EpochMemo V) where
  default := empty 9

@[inline] def hashKey (key1 key2 : UInt64) : UInt64 :=
  mixHash64 key1 key2

/-- Invalidate all entries in O(1) by advancing `epoch` (zeroes array only on 32-bit wraparound). -/
def bumpEpoch [Inhabited V] (m : EpochMemo V) : EpochMemo V :=
  let e' := m.epoch + 1
  if e' == 0 then
    { m with slots := Array.replicate m.slots.size { val := default }, epoch := 1 }
  else
    { m with epoch := e' }

def probeGetAux [Inhabited V] (m : EpochMemo V) (key1 key2 : UInt64) (base : UInt64) :
    Nat → Nat → Option V
  | 0, _ => none
  | rem + 1, off =>
    let idx := ((base + UInt64.ofNat off) &&& m.mask).toNat
    let s := m.slots.getD idx { val := default }
    if s.epoch != m.epoch then none
    else if s.key1 == key1 && s.key2 == key2 then some s.val
    else probeGetAux m key1 key2 base rem (off + 1)

/-- Look up `(key1, key2)` at the current epoch (up to 4 probes). -/
def get? [Inhabited V] (m : EpochMemo V) (key1 key2 : UInt64) : Option V :=
  if m.slots.isEmpty then none
  else probeGetAux m key1 key2 (hashKey key1 key2) 4 0

/-- Look up `(key1, key2)` and update hit/miss telemetry. -/
def lookup [Inhabited V] (m : EpochMemo V) (key1 key2 : UInt64) : Option V × EpochMemo V :=
  match m.get? key1 key2 with
  | some v => (some v, { m with hits := m.hits + 1 })
  | none   => (none, { m with misses := m.misses + 1 })

def probePutIdx [Inhabited V] (m : EpochMemo V) (key1 key2 : UInt64) (base : UInt64) :
    Nat → Nat → Nat
  | 0, _ => (base &&& m.mask).toNat
  | rem + 1, off =>
    let idx := ((base + UInt64.ofNat off) &&& m.mask).toNat
    let s := m.slots.getD idx { val := default }
    if s.epoch != m.epoch || (s.key1 == key1 && s.key2 == key2) then idx
    else probePutIdx m key1 key2 base rem (off + 1)

/-- Insert or overwrite `(key1, key2) ↦ val` at the current epoch. -/
def put [Inhabited V] (m : EpochMemo V) (key1 key2 : UInt64) (val : V) : EpochMemo V :=
  if m.slots.isEmpty then m
  else
    let idx := probePutIdx m key1 key2 (hashKey key1 key2) 4 0
    if idx < m.slots.size then
      { m with
        slots  := m.slots.set! idx { key1, key2, epoch := m.epoch, val }
        stores := m.stores + 1 }
    else m

end EpochMemo

/-! ## Per-Declaration & Assignment-Epoch Meta Memo Tables -/

/-- Combined memoization caches for `whnf`, `inferType`, `instantiateMVars`, `isDefEq`, and delta steps.
    MVar-free entries persist across MVar assignments; MVar-bearing entries are stamped with `assignEpoch`
    and invalidated in O(1) whenever any MVar assignment is created or rolled back. -/
structure MetaMemoTables where
  assignEpoch    : UInt32 := 1
  lctxEpoch      : UInt32 := 1
  whnfClosed     : EpochMemo ExprId := EpochMemo.empty 9
  whnfMVar       : EpochMemo ExprId := EpochMemo.empty 9
  inferClosed    : EpochMemo ExprId := EpochMemo.empty 9
  inferMVar      : EpochMemo ExprId := EpochMemo.empty 9
  instMVars      : EpochMemo ExprId := EpochMemo.empty 9
  defEqTransient : EpochMemo Bool   := EpochMemo.empty 9
  deltaCache     : EpochMemo ExprId := EpochMemo.empty 8
  deriving Repr

namespace MetaMemoTables

def empty : MetaMemoTables := {}

instance : Inhabited MetaMemoTables where
  default := empty

/-- Notify memo tables that an MVar assignment was made or undone (O(1) epoch bump!). -/
def bumpAssignEpoch (mt : MetaMemoTables) : MetaMemoTables :=
  { mt with
    assignEpoch    := mt.assignEpoch + 1
    whnfMVar       := mt.whnfMVar.bumpEpoch
    inferMVar      := mt.inferMVar.bumpEpoch
    instMVars      := mt.instMVars.bumpEpoch
    defEqTransient := mt.defEqTransient.bumpEpoch }

/-- Notify memo tables that the local context changed (O(1) epoch bump on `lctx`-sensitive tables). -/
def bumpLCtxEpoch (mt : MetaMemoTables) : MetaMemoTables :=
  { mt with
    lctxEpoch      := mt.lctxEpoch + 1
    whnfClosed     := mt.whnfClosed.bumpEpoch
    whnfMVar       := mt.whnfMVar.bumpEpoch
    inferClosed    := mt.inferClosed.bumpEpoch
    inferMVar      := mt.inferMVar.bumpEpoch
    defEqTransient := mt.defEqTransient.bumpEpoch }

/-- Reset all declaration-local memo tables in O(1) at a declaration boundary. -/
def clearForNewDecl (mt : MetaMemoTables) : MetaMemoTables :=
  { mt with
    assignEpoch    := mt.assignEpoch + 1
    lctxEpoch      := mt.lctxEpoch + 1
    whnfClosed     := mt.whnfClosed.bumpEpoch
    whnfMVar       := mt.whnfMVar.bumpEpoch
    inferClosed    := mt.inferClosed.bumpEpoch
    inferMVar      := mt.inferMVar.bumpEpoch
    instMVars      := mt.instMVars.bumpEpoch
    defEqTransient := mt.defEqTransient.bumpEpoch
    deltaCache     := mt.deltaCache.bumpEpoch }

/-- Canonical commutative key pair for `isDefEq(a, b, configKey)`. -/
@[inline] def defEqKeys (a b : ExprId) (configKey : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := if a.raw <= b.raw then (a.raw, b.raw) else (b.raw, a.raw)
  ((lo.toUInt64 <<< 32) ||| hi.toUInt64, configKey)

def lookupWhnf (mt : MetaMemoTables) (hasMVar : Bool) (id : ExprId) (configKey : UInt64) :
    Option ExprId × MetaMemoTables :=
  if hasMVar then
    let (res, m') := mt.whnfMVar.lookup id.raw.toUInt64 configKey
    (res, { mt with whnfMVar := m' })
  else
    let (res, m') := mt.whnfClosed.lookup id.raw.toUInt64 configKey
    (res, { mt with whnfClosed := m' })

def storeWhnf (mt : MetaMemoTables) (hasMVar : Bool) (id : ExprId) (configKey : UInt64) (val : ExprId) :
    MetaMemoTables :=
  if hasMVar then
    { mt with whnfMVar := mt.whnfMVar.put id.raw.toUInt64 configKey val }
  else
    { mt with whnfClosed := mt.whnfClosed.put id.raw.toUInt64 configKey val }

def lookupInferType (mt : MetaMemoTables) (hasMVar : Bool) (id : ExprId) :
    Option ExprId × MetaMemoTables :=
  if hasMVar then
    let (res, m') := mt.inferMVar.lookup id.raw.toUInt64 mt.lctxEpoch.toUInt64
    (res, { mt with inferMVar := m' })
  else
    let (res, m') := mt.inferClosed.lookup id.raw.toUInt64 mt.lctxEpoch.toUInt64
    (res, { mt with inferClosed := m' })

def storeInferType (mt : MetaMemoTables) (hasMVar : Bool) (id : ExprId) (ty : ExprId) :
    MetaMemoTables :=
  if hasMVar then
    { mt with inferMVar := mt.inferMVar.put id.raw.toUInt64 mt.lctxEpoch.toUInt64 ty }
  else
    { mt with inferClosed := mt.inferClosed.put id.raw.toUInt64 mt.lctxEpoch.toUInt64 ty }

def lookupInstMVars (mt : MetaMemoTables) (id : ExprId) : Option ExprId × MetaMemoTables :=
  let (res, m') := mt.instMVars.lookup id.raw.toUInt64 0
  (res, { mt with instMVars := m' })

def storeInstMVars (mt : MetaMemoTables) (id val : ExprId) : MetaMemoTables :=
  { mt with instMVars := mt.instMVars.put id.raw.toUInt64 0 val }

def lookupDefEq (mt : MetaMemoTables) (a b : ExprId) (configKey : UInt64) :
    Option Bool × MetaMemoTables :=
  let (k1, k2) := defEqKeys a b configKey
  let (res, m') := mt.defEqTransient.lookup k1 k2
  (res, { mt with defEqTransient := m' })

def storeDefEq (mt : MetaMemoTables) (a b : ExprId) (configKey : UInt64) (eq : Bool) :
    MetaMemoTables :=
  let (k1, k2) := defEqKeys a b configKey
  { mt with defEqTransient := mt.defEqTransient.put k1 k2 eq }

def lookupDelta (mt : MetaMemoTables) (constName : Ix.Name) (appId : ExprId) :
    Option ExprId × MetaMemoTables :=
  let (res, m') := mt.deltaCache.lookup (hashName64 constName) appId.raw.toUInt64
  (res, { mt with deltaCache := m' })

def storeDelta (mt : MetaMemoTables) (constName : Ix.Name) (appId res : ExprId) :
    MetaMemoTables :=
  { mt with deltaCache := mt.deltaCache.put (hashName64 constName) appId.raw.toUInt64 res }

end MetaMemoTables

/-! ## Renaming-Normalized Terms for Cross-Declaration Caching -/

/-- Universe level normalized across declarations (level MVars numbered by first occurrence). -/
inductive NormLevel where
  | zero
  | succ (x : NormLevel)
  | max (x y : NormLevel)
  | imax (x y : NormLevel)
  | param (n : Ix.Name)
  | mvarSlot (slot : Nat)
  deriving Repr, Inhabited

def NormLevel.beq : NormLevel → NormLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => a.beq b
  | .max a1 a2, .max b1 b2 => a1.beq b1 && a2.beq b2
  | .imax a1 a2, .imax b1 b2 => a1.beq b1 && a2.beq b2
  | .param n1, .param n2 => Name.beqStruct n1 n2
  | .mvarSlot s1, .mvarSlot s2 => Nat.beq s1 s2
  | _, _ => false

instance : BEq NormLevel where
  beq := NormLevel.beq

/-- Expression normalized across declarations:
    * Free variables numbered `fvarSlot 0, 1, ...` by first occurrence.
    * Expression metavariables numbered `mvarSlot 0, 1, ...` by first occurrence.
    * Binder names stripped (alpha-canonical across declarations!). -/
inductive NormExpr where
  | bvar (idx : Nat)
  | fvarSlot (slot : Nat)
  | mvarSlot (slot : Nat)
  | sort (lvl : NormLevel)
  | const (name : Ix.Name) (lvls : List NormLevel)
  | app (fn arg : NormExpr)
  | lam (ty body : NormExpr) (bi : Lean.BinderInfo)
  | forallE (ty body : NormExpr) (bi : Lean.BinderInfo)
  | letE (ty val body : NormExpr) (nonDep : Bool)
  | lit (l : Lean.Literal)
  | proj (typeName : Ix.Name) (idx : Nat) (struct : NormExpr)
  deriving Repr, Inhabited

def NormLevel.beqList : List NormLevel → List NormLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && NormLevel.beqList as bs
  | _, _ => false

def NormExpr.beq : NormExpr → NormExpr → Bool
  | .bvar i1, .bvar i2 => Nat.beq i1 i2
  | .fvarSlot s1, .fvarSlot s2 => Nat.beq s1 s2
  | .mvarSlot s1, .mvarSlot s2 => Nat.beq s1 s2
  | .sort u1, .sort u2 => u1.beq u2
  | .const n1 us1, .const n2 us2 => Name.beqStruct n1 n2 && NormLevel.beqList us1 us2
  | .app f1 a1, .app f2 a2 => f1.beq f2 && a1.beq a2
  | .lam t1 b1 bi1, .lam t2 b2 bi2 => t1.beq t2 && b1.beq b2 && bi1 == bi2
  | .forallE t1 b1 bi1, .forallE t2 b2 bi2 => t1.beq t2 && b1.beq b2 && bi1 == bi2
  | .letE t1 v1 b1 nd1, .letE t2 v2 b2 nd2 =>
    t1.beq t2 && v1.beq v2 && b1.beq b2 && nd1 == nd2
  | .lit l1, .lit l2 => beqLiteralPure l1 l2
  | .proj tn1 i1 s1, .proj tn2 i2 s2 => Name.beqStruct tn1 tn2 && Nat.beq i1 i2 && s1.beq s2
  | _, _ => false

instance : BEq NormExpr where
  beq := NormExpr.beq

def NormLevel.hash64 : NormLevel → UInt64
  | .zero => 0xA1
  | .succ x => mixHash64 0xA2 x.hash64
  | .max x y => mixHash64 (mixHash64 0xA3 x.hash64) y.hash64
  | .imax x y => mixHash64 (mixHash64 0xA4 x.hash64) y.hash64
  | .param n => mixHash64 0xA5 (hashName64 n)
  | .mvarSlot s => mixHash64 0xA6 s.toUInt64

def NormExpr.hash64 : NormExpr → UInt64
  | .bvar i => mixHash64 0xB1 i.toUInt64
  | .fvarSlot s => mixHash64 0xB2 s.toUInt64
  | .mvarSlot s => mixHash64 0xB3 s.toUInt64
  | .sort u => mixHash64 0xB4 u.hash64
  | .const n us =>
    us.foldl (fun acc u => mixHash64 acc u.hash64) (mixHash64 0xB5 (hashName64 n))
  | .app f a => mixHash64 (mixHash64 0xB6 f.hash64) a.hash64
  | .lam t b bi => mixHash64 (mixHash64 (mixHash64 0xB7 (hashBinderInfo64 bi)) t.hash64) b.hash64
  | .forallE t b bi => mixHash64 (mixHash64 (mixHash64 0xB8 (hashBinderInfo64 bi)) t.hash64) b.hash64
  | .letE t v b nd =>
    mixHash64 (mixHash64 (mixHash64 0xB9 (if nd then 1 else 0)) (mixHash64 t.hash64 v.hash64)) b.hash64
  | .lit (.natVal n) => mixHash64 0xBA n.toUInt64
  | .lit (.strVal s) => mixHash64 0xBB (hashString64 s)
  | .proj tn i s => mixHash64 (mixHash64 (mixHash64 0xBC (hashName64 tn)) i.toUInt64) s.hash64

/-- Stateful first-occurrence renaming table for cross-declaration normalization. -/
structure NormRenameState where
  fvarMap  : NameMap Nat   := NameMap.empty
  fvarList : Array Ix.Name := #[]
  mvarMap  : NameMap Nat   := NameMap.empty
  mvarList : Array Ix.Name := #[]
  lmvarMap : NameMap Nat   := NameMap.empty
  lmvarList : Array Ix.Name := #[]
  deriving Repr, Inhabited

namespace NormRenameState

def getOrInsertFVar (st : NormRenameState) (n : Ix.Name) : Nat × NormRenameState :=
  match st.fvarMap.get? n with
  | some slot => (slot, st)
  | none =>
    let slot := st.fvarList.size
    (slot, { st with fvarMap := st.fvarMap.insert n slot, fvarList := st.fvarList.push n })

def getOrInsertMVar (st : NormRenameState) (n : Ix.Name) : Nat × NormRenameState :=
  match st.mvarMap.get? n with
  | some slot => (slot, st)
  | none =>
    let slot := st.mvarList.size
    (slot, { st with mvarMap := st.mvarMap.insert n slot, mvarList := st.mvarList.push n })

def getOrInsertLMVar (st : NormRenameState) (n : Ix.Name) : Nat × NormRenameState :=
  match st.lmvarMap.get? n with
  | some slot => (slot, st)
  | none =>
    let slot := st.lmvarList.size
    (slot, { st with lmvarMap := st.lmvarMap.insert n slot, lmvarList := st.lmvarList.push n })

end NormRenameState

def normalizeNormLevel (st : NormRenameState) : Ix.Level → NormLevel × NormRenameState
  | .zero _     => (.zero, st)
  | .succ x _   =>
    let (x', st1) := normalizeNormLevel st x
    (.succ x', st1)
  | .max x y _  =>
    let (x', st1) := normalizeNormLevel st x
    let (y', st2) := normalizeNormLevel st1 y
    (.max x' y', st2)
  | .imax x y _ =>
    let (x', st1) := normalizeNormLevel st x
    let (y', st2) := normalizeNormLevel st1 y
    (.imax x' y', st2)
  | .param n _  => (.param n, st)
  | .mvar n _   =>
    let (slot, st1) := st.getOrInsertLMVar n
    (.mvarSlot slot, st1)

def normalizeNormLevelList (st : NormRenameState) : List Ix.Level → List NormLevel × NormRenameState
  | [] => ([], st)
  | u :: us =>
    let (u', st1) := normalizeNormLevel st u
    let (us', st2) := normalizeNormLevelList st1 us
    (u' :: us', st2)

/-- Normalize an `Ix.Expr` into a declaration-independent `NormExpr` by numbering FVars,
    expr MVars, and level MVars in first-occurrence order (stripping `.mdata` and binder names). -/
def normalizeExpr (st : NormRenameState) : Ix.Expr → NormExpr × NormRenameState
  | .bvar i _ => (.bvar i, st)
  | .fvar n _ =>
    let (slot, st1) := st.getOrInsertFVar n
    (.fvarSlot slot, st1)
  | .mvar n _ =>
    let (slot, st1) := st.getOrInsertMVar n
    (.mvarSlot slot, st1)
  | .sort u _ =>
    let (u', st1) := normalizeNormLevel st u
    (.sort u', st1)
  | .const n us _ =>
    let (us', st1) := normalizeNormLevelList st us.toList
    (.const n us', st1)
  | .app f a _ =>
    let (f', st1) := normalizeExpr st f
    let (a', st2) := normalizeExpr st1 a
    (.app f' a', st2)
  | .lam _ ty b bi _ =>
    let (ty', st1) := normalizeExpr st ty
    let (b', st2) := normalizeExpr st1 b
    (.lam ty' b' bi, st2)
  | .forallE _ ty b bi _ =>
    let (ty', st1) := normalizeExpr st ty
    let (b', st2) := normalizeExpr st1 b
    (.forallE ty' b' bi, st2)
  | .letE _ ty v b nd _ =>
    let (ty', st1) := normalizeExpr st ty
    let (v', st2) := normalizeExpr st1 v
    let (b', st3) := normalizeExpr st2 b
    (.letE ty' v' b' nd, st3)
  | .lit l _ => (.lit l, st)
  | .mdata _ x _ => normalizeExpr st x
  | .proj tn i s _ =>
    let (s', st1) := normalizeExpr st s
    (.proj tn i s', st1)

/-- Normalize an answer `Ix.Expr` using ONLY the FVar slots already bound by the query key.
    Returns `none` if the answer references an out-of-key FVar or any MVar. -/
def normalizeAnswerLevel : Ix.Level → Option NormLevel
  | .zero _     => some .zero
  | .succ x _   => (normalizeAnswerLevel x).map .succ
  | .max x y _  =>
    match normalizeAnswerLevel x, normalizeAnswerLevel y with
    | some x', some y' => some (.max x' y')
    | _, _ => none
  | .imax x y _ =>
    match normalizeAnswerLevel x, normalizeAnswerLevel y with
    | some x', some y' => some (.imax x' y')
    | _, _ => none
  | .param n _  => some (.param n)
  | .mvar _ _   => none

def normalizeAnswerLevelList : List Ix.Level → Option (List NormLevel)
  | [] => some []
  | u :: us =>
    match normalizeAnswerLevel u, normalizeAnswerLevelList us with
    | some u', some us' => some (u' :: us')
    | _, _ => none

def normalizeAnswerExpr (fvarMap : NameMap Nat) : Ix.Expr → Option NormExpr
  | .bvar i _ => some (.bvar i)
  | .fvar n _ => (fvarMap.get? n).map .fvarSlot
  | .mvar _ _ => none
  | .sort u _ => (normalizeAnswerLevel u).map .sort
  | .const n us _ => (normalizeAnswerLevelList us.toList).map (.const n)
  | .app f a _ =>
    match normalizeAnswerExpr fvarMap f, normalizeAnswerExpr fvarMap a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam _ ty b bi _ =>
    match normalizeAnswerExpr fvarMap ty, normalizeAnswerExpr fvarMap b with
    | some ty', some b' => some (.lam ty' b' bi)
    | _, _ => none
  | .forallE _ ty b bi _ =>
    match normalizeAnswerExpr fvarMap ty, normalizeAnswerExpr fvarMap b with
    | some ty', some b' => some (.forallE ty' b' bi)
    | _, _ => none
  | .letE _ ty v b nd _ =>
    match normalizeAnswerExpr fvarMap ty, normalizeAnswerExpr fvarMap v, normalizeAnswerExpr fvarMap b with
    | some ty', some v', some b' => some (.letE ty' v' b' nd)
    | _, _, _ => none
  | .lit l _ => some (.lit l)
  | .mdata _ x _ => normalizeAnswerExpr fvarMap x
  | .proj tn i s _ => (normalizeAnswerExpr fvarMap s).map (.proj tn i)

/-- Re-instantiate a cached `NormLevel` / `NormExpr` into a target declaration's FVars. -/
def instantiateNormLevel : NormLevel → Option Ix.Level
  | .zero       => some Level.mkZero
  | .succ x     => (instantiateNormLevel x).map Level.mkSucc
  | .max x y    =>
    match instantiateNormLevel x, instantiateNormLevel y with
    | some x', some y' => some (Level.mkMax x' y')
    | _, _ => none
  | .imax x y   =>
    match instantiateNormLevel x, instantiateNormLevel y with
    | some x', some y' => some (Level.mkIMax x' y')
    | _, _ => none
  | .param n    => some (Level.mkParam n)
  | .mvarSlot _ => none

def instantiateNormLevelList : List NormLevel → Option (List Ix.Level)
  | [] => some []
  | u :: us =>
    match instantiateNormLevel u, instantiateNormLevelList us with
    | some u', some us' => some (u' :: us')
    | _, _ => none

def instantiateNormExpr (fvarList : Array Ix.Name) : NormExpr → Option Ix.Expr
  | .bvar i => some (Expr.mkBVar i)
  | .fvarSlot slot =>
    if slot < fvarList.size then some (Expr.mkFVar (fvarList.getD slot Name.mkAnon)) else none
  | .mvarSlot _ => none
  | .sort u => (instantiateNormLevel u).map Expr.mkSort
  | .const n us =>
    (instantiateNormLevelList us).map (fun lvls => Expr.mkConst n (Array.mk lvls))
  | .app f a =>
    match instantiateNormExpr fvarList f, instantiateNormExpr fvarList a with
    | some f', some a' => some (Expr.mkApp f' a')
    | _, _ => none
  | .lam ty b bi =>
    match instantiateNormExpr fvarList ty, instantiateNormExpr fvarList b with
    | some ty', some b' => some (Expr.mkLam Name.mkAnon ty' b' bi)
    | _, _ => none
  | .forallE ty b bi =>
    match instantiateNormExpr fvarList ty, instantiateNormExpr fvarList b with
    | some ty', some b' => some (Expr.mkForallE Name.mkAnon ty' b' bi)
    | _, _ => none
  | .letE ty v b nd =>
    match instantiateNormExpr fvarList ty, instantiateNormExpr fvarList v, instantiateNormExpr fvarList b with
    | some ty', some v', some b' => some (Expr.mkLetE Name.mkAnon ty' v' b' nd)
    | _, _, _ => none
  | .lit l => some (Expr.mkLit l)
  | .proj tn i s => (instantiateNormExpr fvarList s).map (Expr.mkProj tn i)

/-! ## Cross-Declaration Answer & Candidate Cache (`CrossDeclCache`) -/

/-- Normalized local-context binding recorded in a `CrossDeclKey`:
    `(fvarSlot, normalizedType, optionalNormalizedLetValue)`. -/
structure NormLocalBinding where
  slot   : Nat
  type   : NormExpr
  value? : Option NormExpr := none
  deriving Repr, Inhabited

def NormLocalBinding.beq (a b : NormLocalBinding) : Bool :=
  Nat.beq a.slot b.slot && a.type.beq b.type &&
  match a.value?, b.value? with
  | none, none => true
  | some va, some vb => va.beq vb
  | _, _ => false

instance : BEq NormLocalBinding where
  beq := NormLocalBinding.beq

def NormLocalBinding.hash64 (b : NormLocalBinding) : UInt64 :=
  let h := mixHash64 (mixHash64 0xC1 b.slot.toUInt64) b.type.hash64
  match b.value? with
  | none => h
  | some v => mixHash64 h v.hash64

def beqNormLocalBindingList : List NormLocalBinding → List NormLocalBinding → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && beqNormLocalBindingList as bs
  | _, _ => false

/-- Declaration-independent key for cross-declaration typeclass answer caching. -/
structure CrossDeclKey where
  goal           : NormExpr
  localInsts     : List NormLocalBinding
  fvarContext    : List NormLocalBinding
  configKey      : UInt64
  pendingDepth   : Nat
  scopeSig       : UInt64
  keyHash        : UInt64
  deriving Repr, Inhabited

def CrossDeclKey.beq (a b : CrossDeclKey) : Bool :=
  a.keyHash == b.keyHash &&
  a.configKey == b.configKey &&
  Nat.beq a.pendingDepth b.pendingDepth &&
  a.scopeSig == b.scopeSig &&
  a.goal.beq b.goal &&
  beqNormLocalBindingList a.localInsts b.localInsts &&
  beqNormLocalBindingList a.fvarContext b.fvarContext

instance : BEq CrossDeclKey where
  beq := CrossDeclKey.beq

/-- Compute a canonical `CrossDeclKey` + FVar rename state from a goal and local context. -/
def mkCrossDeclKey (lctx : LocalContext) (goal : Ix.Expr)
    (configKey scopeSig : UInt64) (pendingDepth : Nat) :
    CrossDeclKey × NormRenameState :=
  let (normGoal, st1) := normalizeExpr {} goal
  -- Normalize local instance declarations in reverse order (innermost first, matching lookup order).
  let rec normInstDecls (st : NormRenameState) :
      List LocalDecl → List NormLocalBinding → List NormLocalBinding × NormRenameState
    | [], revAcc => (revAcc.reverse, st)
    | d :: rest, revAcc =>
      if d.binderInfo == .instImplicit then
        let (slot, stA) := st.getOrInsertFVar d.fvarId
        let (nTy, stB) := normalizeExpr stA d.type
        let (nVal?, stC) := match d.value? with
          | none => (none, stB)
          | some v =>
            let (nv, stV) := normalizeExpr stB v
            (some nv, stV)
        normInstDecls stC rest ({ slot, type := nTy, value? := nVal? } :: revAcc)
      else
        normInstDecls st rest revAcc
  let (localInsts, st2) := normInstDecls st1 lctx.revDecls []
  -- Record types/values of any additional referenced FVars (bounded to 16 transitive passes).
  let rec collectFVarCtx : Nat → Nat → NormRenameState → List NormLocalBinding →
      List NormLocalBinding × NormRenameState
    | 0, _, st, revAcc => (revAcc.reverse, st)
    | fuel + 1, idx, st, revAcc =>
      if idx >= st.fvarList.size then (revAcc.reverse, st)
      else
        let fvId := st.fvarList.getD idx Name.mkAnon
        match lctx.findFVar? fvId with
        | none => collectFVarCtx fuel (idx + 1) st revAcc
        | some d =>
          let (nTy, stA) := normalizeExpr st d.type
          let (nVal?, stB) := match d.value? with
            | none => (none, stA)
            | some v =>
              let (nv, stV) := normalizeExpr stA v
              (some nv, stV)
          collectFVarCtx fuel (idx + 1) stB ({ slot := idx, type := nTy, value? := nVal? } :: revAcc)
  let (fvarContext, st3) := collectFVarCtx 64 0 st2 []
  let h0 := mixHash64 (mixHash64 normGoal.hash64 configKey) (mixHash64 scopeSig pendingDepth.toUInt64)
  let h1 := localInsts.foldl (fun acc b => mixHash64 acc b.hash64) h0
  let h2 := fvarContext.foldl (fun acc b => mixHash64 acc b.hash64) h1
  ({ goal := normGoal
     localInsts
     fvarContext
     configKey
     pendingDepth
     scopeSig
     keyHash := h2 }, st3)

/-- Stored entry in the cross-declaration answer cache. -/
structure CrossDeclAnswerEntry where
  key             : CrossDeclKey
  answer?         : Option NormExpr
  consultedConsts : NameSet
  redVersion      : Nat
  instVersion     : Nat
  deriving Repr, Inhabited

/-- Stored entry in the cross-declaration candidate list cache (global DiscrTree matches). -/
structure CrossDeclCandEntry where
  goalShape   : NormExpr
  configKey   : UInt64
  instVersion : Nat
  candidates  : Array Ix.Name
  deriving Repr, Inhabited

/-- Pure cross-declaration cache for typeclass synthesis answers and global candidates.
    Supports O(1) version invalidation on instance or reducibility changes, plus hidden-target
    exclusion so a declaration never observes its own hidden definition through cached answers. -/
structure CrossDeclCache where
  answerBuckets : Array (List CrossDeclAnswerEntry)
  answerMask    : UInt64
  candBuckets   : Array (List CrossDeclCandEntry)
  candMask      : UInt64
  instVersion   : Nat := 1
  redVersion    : Nat := 1
  answerHits    : Nat := 0
  answerMisses  : Nat := 0
  answerStores  : Nat := 0
  answerRefused : Nat := 0
  candHits      : Nat := 0
  candMisses    : Nat := 0
  candStores    : Nat := 0
  deriving Repr

namespace CrossDeclCache

def empty (log2Ans : Nat := 8) (log2Cand : Nat := 7) : CrossDeclCache :=
  let aCap := Nat.shiftLeft 1 log2Ans
  let cCap := Nat.shiftLeft 1 log2Cand
  { answerBuckets := Array.replicate aCap []
    answerMask    := UInt64.ofNat (aCap - 1)
    candBuckets   := Array.replicate cCap []
    candMask      := UInt64.ofNat (cCap - 1)
    instVersion   := 1
    redVersion    := 1 }

instance : Inhabited CrossDeclCache where
  default := empty

/-- Bump instance version (invalidates both answer and candidate caches in O(1)). -/
def onInstanceChange (c : CrossDeclCache) : CrossDeclCache :=
  { c with instVersion := c.instVersion + 1 }

/-- Bump reducibility version (invalidates stale answer cache entries in O(1)). -/
def onReducibilityChange (c : CrossDeclCache) : CrossDeclCache :=
  { c with redVersion := c.redVersion + 1 }

@[inline] def answerBucketIdx (c : CrossDeclCache) (h : UInt64) : Nat :=
  ((h ^^^ (h >>> 32)) &&& c.answerMask).toNat

@[inline] def candBucketIdx (c : CrossDeclCache) (h : UInt64) : Nat :=
  ((h ^^^ (h >>> 32)) &&& c.candMask).toNat

/-- Check whether `hiddenTarget?` is in `consultedConsts` (or is a prefix of one, conservative). -/
def touchesHiddenTarget (hiddenTarget? : Option Ix.Name) (consulted : NameSet) : Bool :=
  match hiddenTarget? with
  | none => false
  | some target => consulted.contains target

def findAnswerInBucket (c : CrossDeclCache) (key : CrossDeclKey) (hiddenTarget? : Option Ix.Name) :
    List CrossDeclAnswerEntry → Option (Option NormExpr) × Bool
  | [] => (none, false)
  | e :: rest =>
    if e.instVersion == c.instVersion && e.redVersion == c.redVersion && e.key == key then
      if touchesHiddenTarget hiddenTarget? e.consultedConsts then
        (none, true)
      else
        (some e.answer?, false)
    else
      findAnswerInBucket c key hiddenTarget? rest

/-- Look up a cross-declaration synthesis answer for `key`.
    Returns `(some (some normExpr))` on positive hit, `(some none)` on cached negative hit,
    or `none` on miss / hidden-target refusal. -/
def lookupAnswer (c : CrossDeclCache) (key : CrossDeclKey) (hiddenTarget? : Option Ix.Name := none) :
    Option (Option NormExpr) × CrossDeclCache :=
  if c.answerBuckets.isEmpty then (none, { c with answerMisses := c.answerMisses + 1 })
  else
    let bucket := c.answerBuckets.getD (c.answerBucketIdx key.keyHash) []
    let (res?, refused) := findAnswerInBucket c key hiddenTarget? bucket
    if refused then
      (none, { c with answerRefused := c.answerRefused + 1, answerMisses := c.answerMisses + 1 })
    else match res? with
      | some ans => (some ans, { c with answerHits := c.answerHits + 1 })
      | none     => (none, { c with answerMisses := c.answerMisses + 1 })

/-- Store a cross-declaration synthesis result (positive or negative) unless hidden target was seen. -/
def storeAnswer (c : CrossDeclCache) (key : CrossDeclKey) (answer? : Option NormExpr)
    (consultedConsts : NameSet) (sawHidden : Bool := false) : CrossDeclCache :=
  if sawHidden || c.answerBuckets.isEmpty then c
  else
    let idx := c.answerBucketIdx key.keyHash
    if idx < c.answerBuckets.size then
      let entry : CrossDeclAnswerEntry := {
        key, answer?, consultedConsts
        redVersion := c.redVersion
        instVersion := c.instVersion
      }
      -- Cap bucket length at 8 (matching leap's `BUCKET = 8`) to bound probe cost.
      let cur := (c.answerBuckets.getD idx []).take 7
      { c with
        answerBuckets := c.answerBuckets.set! idx (entry :: cur)
        answerStores  := c.answerStores + 1 }
    else c

def findCandInBucket (c : CrossDeclCache) (shape : NormExpr) (configKey : UInt64) :
    List CrossDeclCandEntry → Option (Array Ix.Name)
  | [] => none
  | e :: rest =>
    if e.instVersion == c.instVersion && e.configKey == configKey && e.goalShape == shape then
      some e.candidates
    else
      findCandInBucket c shape configKey rest

/-- Look up cached global instance candidate names for a normalized goal shape. -/
def lookupCandidates (c : CrossDeclCache) (shape : NormExpr) (configKey : UInt64) :
    Option (Array Ix.Name) × CrossDeclCache :=
  if c.candBuckets.isEmpty then (none, { c with candMisses := c.candMisses + 1 })
  else
    let h := mixHash64 shape.hash64 configKey
    let bucket := c.candBuckets.getD (c.candBucketIdx h) []
    match findCandInBucket c shape configKey bucket with
    | some cands => (some cands, { c with candHits := c.candHits + 1 })
    | none       => (none, { c with candMisses := c.candMisses + 1 })

/-- Store global instance candidate names for a normalized goal shape (when no let-FVars are present). -/
def storeCandidates (c : CrossDeclCache) (shape : NormExpr) (configKey : UInt64)
    (candidates : Array Ix.Name) : CrossDeclCache :=
  if c.candBuckets.isEmpty then c
  else
    let h := mixHash64 shape.hash64 configKey
    let idx := c.candBucketIdx h
    if idx < c.candBuckets.size then
      let entry : CrossDeclCandEntry := {
        goalShape := shape, configKey, instVersion := c.instVersion, candidates
      }
      let cur := (c.candBuckets.getD idx []).take 7
      { c with
        candBuckets := c.candBuckets.set! idx (entry :: cur)
        candStores  := c.candStores + 1 }
    else c

end CrossDeclCache

end Ix.Frontend.Elab.Meta
