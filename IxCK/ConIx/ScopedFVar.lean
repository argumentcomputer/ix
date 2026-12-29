module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask

@[expose] public section

/-!
# Scoped Canonical `fvar` Reuse Table & Renaming Hooks (`IxCK.ConIx.ScopedFVar`)

Implements Multiplier (iii) of `ConIx-KHM` (`con-ix-06-design.md` §2.2):
* `ScopedFVarTable` maps `(outer_fvar, domain_type) ↦ canonFVarId` (for `∀`/`λ`
  binders) and `(outer_fvar, domain_type, let_val, open_count) ↦ canonFVarId`
  (for `let` binders) using fixed-capacity `EpochMap64` tables (`O(1)` reset).
* **Strict monotonicity invariant (`ActiveScopeChainInv`):**
  Every canonical ID `v` minted under `parentFVar` satisfies `parentFVar < v`
  (with `0 < v_0 < v_1 < ... < v_{d-1}` along every active binder stack),
  guaranteeing that the bijection `fromSeqRenaming : m ↦ v_m` between canonical
  IDs and sequential checker IDs `0 .. d - 1` is strictly order-preserving and
  injective (`Apart`).
* **Clean structural hooks for Track 3 (`IxCK.ConIx.Verify.RenameFVar`):**
  Provides `renFVarExpr`, `OccFVarExpr`, `ApartPred`, `toSeqRenaming`,
  `fromSeqRenaming`, `StrictlyAscending`, `ParentMonotone`, and `ScopeValid`
  so Track 3 can prove `defEq_renFVar_two`, `infer_renFVar_two`, and
  `red_renFVar_two` directly without refactoring Track 1.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Expr)

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-- Maximum canonical `fvar` ID per session (`65534`; ID `0` is top-level sentinel). -/
def maxCanonFVarId : UInt32 := 65534

/-- Default maximum active binder nesting depth (`4096`). -/
def defaultMaxBinderDepth : Nat := 4096

/-- Unboxed monomorphic return value from opening a scoped canonical `fvar`
(`fvarExpr == fallbackSentinel32` signals capacity overflow → delegate to `IxCK.Native`). -/
structure OpenFVarRes where
  arena    : ConIxArena
  fvarId   : UInt32
  fvarExpr : ExprId
  deriving Inhabited

/-- Per-worker scoped canonical `fvar` reuse table.
All arrays are fixed-capacity `.packed .w32` / `.packed .w64` allocated once at
worker startup and reset in `O(1)` at session epoch boundaries. -/
structure ScopedFVarTable where
  /-- Epoch map: `packPair31 parentFVar domTy ↦ canonFVarId` (`1 .. maxFVars - 1`). -/
  byParentDom : EpochMap64
  /-- Epoch map for let-binders: hashed `(parentFVar, domTy, letVal, openCount) ↦ canonFVarId`. -/
  byLetKey    : EpochMap64
  /-- Domain type `ExprId` for each canonical `fvar` ID `v`. -/
  fvarDom     : Array UInt32
  /-- Interned `etagFVar` `ExprId` for each canonical `fvar` ID `v`. -/
  fvarExpr    : Array UInt32
  /-- Enclosing parent canonical `fvar` ID (`0` at top level), satisfying `fvarParent[v] < v`. -/
  fvarParent  : Array UInt32
  /-- Associated `let` value (`nullHandle` for `∀`/`λ` binders). -/
  fvarLetVal  : Array UInt32
  /-- Open binder depth at which a `let`-binder was minted (0 for `∀`/`λ`). -/
  fvarOpenCnt : Array UInt32
  /-- Strictly ascending stack of currently open canonical `fvar` IDs (`0 < v_0 < ... < v_{d-1}`). -/
  activeStack : Array UInt32
  /-- Current number of open binders `d`. -/
  activeDepth : UInt32
  /-- Next fresh canonical `fvar` ID (`1` at session start). -/
  nextFVarId  : UInt32
  /-- Maximum `fvar` table entries (`≤ 65534`). -/
  maxFVars    : UInt32
  /-- Maximum active stack depth. -/
  activeCap   : UInt32
  deriving Inhabited

namespace ScopedFVarTable

/-- Allocate a fresh fixed-capacity `ScopedFVarTable`. -/
def empty (maxFVars : Nat := 8192) (maxDepth : Nat := 1024) : ScopedFVarTable :=
  let mf := natMin maxCanonFVarId.toNat (if Nat.blt maxFVars 64 then 64 else maxFVars)
  let md := if Nat.blt maxDepth 64 then 64 else maxDepth
  let mapCap := roundUpPow2 (mf * 2) 128 131072
  { byParentDom := EpochMap64.empty mapCap 8
    byLetKey    := EpochMap64.empty (roundUpPow2 (mf / 2) 64 32768) 8
    fvarDom     := mkFill32 mf nullHandle
    fvarExpr    := mkFill32 mf nullHandle
    fvarParent  := mkFill32 mf (0 : UInt32)
    fvarLetVal  := mkFill32 mf nullHandle
    fvarOpenCnt := mkFill32 mf (0 : UInt32)
    activeStack := mkFill32 md (0 : UInt32)
    activeDepth := (0 : UInt32)
    nextFVarId  := (1 : UInt32)
    maxFVars    := UInt32.ofNat mf
    activeCap   := UInt32.ofNat md }

/-- `O(1)` session reset (2 scalar stores; `byParentDom`/`byLetKey` auto-invalidate via `curEpoch + 1`). -/
@[inline] def resetSession (t : ScopedFVarTable) : ScopedFVarTable :=
  { t with
    activeDepth := (0 : UInt32)
    nextFVarId  := (1 : UInt32) }

/-- Linearly zero epoch stamps (called ONLY on `maxEpoch32` wraparound). -/
@[inline] def clearStamps (t : ScopedFVarTable) : ScopedFVarTable :=
  let bpd := t.byParentDom; let blk := t.byLetKey
  let fd := t.fvarDom; let fe := t.fvarExpr; let fp := t.fvarParent
  let flv := t.fvarLetVal; let foc := t.fvarOpenCnt; let stk := t.activeStack
  let ad := t.activeDepth; let nfv := t.nextFVarId; let mf := t.maxFVars; let ac := t.activeCap
  ⟨bpd.clearStamps, blk.clearStamps, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩

/-- Whether canonical `fvar` budget reached 75% (triggers proactive `O(1)` session reset). -/
@[inline] def needsReset (t : ScopedFVarTable) : Bool :=
  u32Le ((t.maxFVars * (3 : UInt32)) >>> (2 : UInt32)) t.nextFVarId

/-- Reset only the active binder stack depth between tasks while keeping canonical IDs warm! -/
@[inline] def resetActiveDepth (t : ScopedFVarTable) : ScopedFVarTable :=
  { t with activeDepth := (0 : UInt32) }

/-- Innermost currently open canonical `fvar` ID (`0` at top level). -/
@[inline] def currentParent (t : ScopedFVarTable) : UInt32 :=
  if t.activeDepth == (0 : UInt32) then (0 : UInt32)
  else (t.activeStack.getD (t.activeDepth - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)

/-- Domain type `ExprId` recorded for canonical `fvar` ID `v`. -/
@[inline] def domOf (t : ScopedFVarTable) (v : UInt32) : ExprId :=
  (t.fvarDom.getD v.toNat nullHandle) ||| (0 : UInt32)

/-- Expression handle `ExprId` recorded for canonical `fvar` ID `v`. -/
@[inline] def exprOf (t : ScopedFVarTable) (v : UInt32) : ExprId :=
  (t.fvarExpr.getD v.toNat nullHandle) ||| (0 : UInt32)

/-- Parent `fvar` ID recorded for canonical `fvar` ID `v`. -/
@[inline] def parentOf (t : ScopedFVarTable) (v : UInt32) : UInt32 :=
  (t.fvarParent.getD v.toNat (0 : UInt32)) ||| (0 : UInt32)

/-- Let-value `ExprId` recorded for canonical `fvar` ID `v` (`nullHandle` for `∀`/`λ`). -/
@[inline] def letValOf (t : ScopedFVarTable) (v : UInt32) : ExprId :=
  (t.fvarLetVal.getD v.toNat nullHandle) ||| (0 : UInt32)

/-- Open count recorded for a `let`-binder `fvar` ID `v`. -/
@[inline] def openCntOf (t : ScopedFVarTable) (v : UInt32) : UInt32 :=
  (t.fvarOpenCnt.getD v.toNat (0 : UInt32)) ||| (0 : UInt32)

/-- Binary search in strictly ascending `activeStack[0 .. activeDepth - 1]` for `v`.
Returns the 0-based sequential depth `m < activeDepth` if active, else `notFound32`. -/
def activeIndexLoop (stk : Array UInt32) (v : UInt32) : Nat → UInt32 → UInt32 → UInt32
  | 0, _, _ => notFound32
  | fuel + 1, lo, hi =>
    if u32Le hi lo then notFound32
    else
      let mid := lo + ((hi - lo) >>> (1 : UInt32))
      let cur := (stk.getD mid.toNat (0 : UInt32)) ||| (0 : UInt32)
      if cur == v then mid
      else if u32Lt cur v then activeIndexLoop stk v fuel (mid + (1 : UInt32)) hi
      else activeIndexLoop stk v fuel lo mid

@[inline] def activeIndexOf (t : ScopedFVarTable) (v : UInt32) : UInt32 :=
  if v == (0 : UInt32) || t.activeDepth == (0 : UInt32) then notFound32
  else activeIndexLoop t.activeStack v 16 (0 : UInt32) t.activeDepth

/-- O(log d) check whether `v` is currently in scope on `activeStack`. -/
@[inline] def isActive (t : ScopedFVarTable) (v : UInt32) : Bool :=
  t.activeIndexOf v != notFound32

/-- Pop the innermost binder from `activeStack` in `O(1)` (canonical IDs remain warm!). -/
@[inline] def closeBinder (t : ScopedFVarTable) : ScopedFVarTable :=
  if t.activeDepth == (0 : UInt32) then t
  else { t with activeDepth := t.activeDepth - (1 : UInt32) }

/-- Key for `byLetKey`: combines `(parentFVar, domTy, letVal, openCount)` into `< 2^62 < 2^63`. -/
@[inline] def packLetKey (parentFVar domTy letVal openCount : UInt32) : UInt64 :=
  let h0 := mix58 (packPair31 parentFVar domTy) (packPair31 openCount letVal)
  packTagHash58 (1 : UInt8) h0

/-- Enter a `∀`/`λ` binder of opened domain `domTy` (`isPrf` marks `isProofFast` if `domTy : Prop`):
* Reuses existing canonical `fvar` ID `v` on `byParentDom` hit (enforcing `parentFVar < v`,
  exact `domTy` equality, and `letVal == nullHandle`);
* Otherwise mints `v := nextFVarId` (`parentFVar < v` by construction!), interns `fvarExpr[v]`,
  and records `(parentFVar, domTy) ↦ v`.
Returns `fallbackSentinel32` on capacity overflow. -/
def openBinder (t : ScopedFVarTable) (a : ConIxArena) (domTy epoch : UInt32)
    (isPrf : Bool := false) : ScopedFVarTable × OpenFVarRes :=
  if u32Le t.activeCap t.activeDepth then
    (t, ⟨a, notFound32, fallbackSentinel32⟩)
  else
    let parent := t.currentParent
    let key := packPair31 parent domTy
    let hit := t.byParentDom.getSessionRaw key epoch
    let validHit :=
      hit != notFound32 &&
      u32Lt parent hit &&
      u32Lt hit t.nextFVarId &&
      t.parentOf hit == parent &&
      t.domOf hit == domTy &&
      t.letValOf hit == nullHandle &&
      a.exprIsProofFast (t.exprOf hit) == isPrf
    if validHit then
      let fExpr := t.exprOf hit
      let d := t.activeDepth.toNat
      let ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩ := t
      let t' : ScopedFVarTable :=
        ⟨bpd, blk, fd, fe, fp, flv, foc, stk.setIfInBounds d hit, ad + (1 : UInt32), nfv, mf, ac⟩
      (t', ⟨a, hit, fExpr⟩)
    else if u32Le t.maxFVars t.nextFVarId || !u32Lt parent t.nextFVarId then
      (t, ⟨a, notFound32, fallbackSentinel32⟩)
    else
      let v := t.nextFVarId
      let (a1, fExpr) := a.mkFVar v domTy epoch isPrf
      if isSentinel32 fExpr then
        (t, ⟨a1, notFound32, fallbackSentinel32⟩)
      else
        let vi := v.toNat
        let d := t.activeDepth.toNat
        let ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩ := t
        let t' : ScopedFVarTable :=
          ⟨bpd.insertSession key v epoch,
           blk,
           fd.setIfInBounds vi domTy,
           fe.setIfInBounds vi fExpr,
           fp.setIfInBounds vi parent,
           flv.setIfInBounds vi nullHandle,
           foc.setIfInBounds vi (0 : UInt32),
           stk.setIfInBounds d v,
           ad + (1 : UInt32),
           nfv + (1 : UInt32),
           mf, ac⟩
        (t', ⟨a1, v, fExpr⟩)

/-- Enter a `let`-binder keyed by `(parentFVar, domTy, letVal, activeDepth)`.
Preserves strict ascending `parentFVar < v` identically to `openBinder`. -/
def openLetBinder (t : ScopedFVarTable) (a : ConIxArena) (domTy letVal epoch : UInt32)
    (isPrf : Bool := false) : ScopedFVarTable × OpenFVarRes :=
  if u32Le t.activeCap t.activeDepth then
    (t, ⟨a, notFound32, fallbackSentinel32⟩)
  else
    let parent := t.currentParent
    let openCnt := t.activeDepth
    let key := packLetKey parent domTy letVal openCnt
    let hit := t.byLetKey.getSessionRaw key epoch
    let validHit :=
      hit != notFound32 &&
      u32Lt parent hit &&
      u32Lt hit t.nextFVarId &&
      t.parentOf hit == parent &&
      t.domOf hit == domTy &&
      t.letValOf hit == letVal &&
      t.openCntOf hit == openCnt &&
      a.exprIsProofFast (t.exprOf hit) == isPrf
    if validHit then
      let fExpr := t.exprOf hit
      let d := t.activeDepth.toNat
      let ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩ := t
      let t' : ScopedFVarTable :=
        ⟨bpd, blk, fd, fe, fp, flv, foc, stk.setIfInBounds d hit, ad + (1 : UInt32), nfv, mf, ac⟩
      (t', ⟨a, hit, fExpr⟩)
    else if u32Le t.maxFVars t.nextFVarId || !u32Lt parent t.nextFVarId then
      (t, ⟨a, notFound32, fallbackSentinel32⟩)
    else
      let v := t.nextFVarId
      let (a1, fExpr) := a.mkFVar v domTy epoch isPrf
      if isSentinel32 fExpr then
        (t, ⟨a1, notFound32, fallbackSentinel32⟩)
      else
        let vi := v.toNat
        let d := t.activeDepth.toNat
        let ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩ := t
        let t' : ScopedFVarTable :=
          ⟨bpd,
           blk.insertSession key v epoch,
           fd.setIfInBounds vi domTy,
           fe.setIfInBounds vi fExpr,
           fp.setIfInBounds vi parent,
           flv.setIfInBounds vi letVal,
           foc.setIfInBounds vi openCnt,
           stk.setIfInBounds d v,
           ad + (1 : UInt32),
           nfv + (1 : UInt32),
           mf, ac⟩
        (t', ⟨a1, v, fExpr⟩)

/-! ## Structural Invariants & Renaming Hooks for Track 3 (`RenameFVar.lean`) -/

/-- Structural free-variable renaming on `Ix.Kernel.Expr md` (leaves `bvar`s untouched,
recursively renames inside `fvar` type annotations too). -/
def renFVarExpr {md : Ix.Kernel.Mode} (ρ : Nat → Nat) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar (ρ idx) (renFVarExpr ρ ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (renFVarExpr ρ f) (renFVarExpr ρ a)
  | .lam ty body mb => .lam (renFVarExpr ρ ty) (renFVarExpr ρ body) mb
  | .forallE ty body mb => .forallE (renFVarExpr ρ ty) (renFVarExpr ρ body) mb
  | .letE ty val body lm =>
    .letE (renFVarExpr ρ ty) (renFVarExpr ρ val) (renFVarExpr ρ body) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (renFVarExpr ρ e)

/-- Occurrence predicate of free variable index `i` inside `e` (including `fvar` types). -/
def OccFVarExpr {md : Ix.Kernel.Mode} : Expr md → Nat → Prop
  | .bvar _, _ => False
  | .fvar idx ty, i => idx = i ∨ OccFVarExpr ty i
  | .sort _, _ => False
  | .const _ _, _ => False
  | .app f a, i => OccFVarExpr f i ∨ OccFVarExpr a i
  | .lam ty body _, i => OccFVarExpr ty i ∨ OccFVarExpr body i
  | .forallE ty body _, i => OccFVarExpr ty i ∨ OccFVarExpr body i
  | .letE ty val body _, i => OccFVarExpr ty i ∨ OccFVarExpr val i ∨ OccFVarExpr body i
  | .lit _, _ => False
  | .proj _ _ e, i => OccFVarExpr e i

/-- Injectivity of `ρ` restricted to predicate `P` (the exact `Apart` hypothesis of
`defEq_renFVar_two` in `con-ix-06-design.md` §2.2). -/
def ApartPred (ρ : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ i j : Nat, P i → P j → ρ i = ρ j → i = j

/-- Forward renaming `m ↦ v_m` from sequential binder index `m < activeDepth` to
canonical `fvar` ID on `activeStack`. -/
def fromSeqRenaming (t : ScopedFVarTable) (m : Nat) : Nat :=
  if Nat.blt m t.activeDepth.toNat then (t.activeStack.getD m (0 : UInt32)).toNat
  else m + t.nextFVarId.toNat

/-- Inverse renaming `v_m ↦ m` from active canonical `fvar` ID back to sequential
depth `0 .. activeDepth - 1`. -/
def toSeqRenaming (t : ScopedFVarTable) (v : Nat) : Nat :=
  let idx := t.activeIndexOf (UInt32.ofNat v)
  if idx != notFound32 then idx.toNat else v + t.activeDepth.toNat

/-- Active stack is strictly ascending: `i < j < activeDepth → v_i < v_j`. -/
def StrictlyAscending (t : ScopedFVarTable) : Prop :=
  ∀ i j : Nat, i < j → j < t.activeDepth.toNat →
    (t.activeStack[i]!).toNat < (t.activeStack[j]!).toNat

/-- Every active canonical `fvar` ID is strictly positive and `< nextFVarId`. -/
def ActiveBounded (t : ScopedFVarTable) : Prop :=
  ∀ i : Nat, i < t.activeDepth.toNat →
    0 < (t.activeStack[i]!).toNat ∧ (t.activeStack[i]!).toNat < t.nextFVarId.toNat

/-- Every minted canonical `fvar` `v` satisfies `fvarParent[v] < v`. -/
def ParentMonotone (t : ScopedFVarTable) : Prop :=
  ∀ v : Nat, 0 < v → v < t.nextFVarId.toNat →
    (t.fvarParent[v]!).toNat < v

/-- Combined structural validity invariant of `ScopedFVarTable` (`ActiveScopeChainInv`). -/
def ScopeValid (t : ScopedFVarTable) (epoch : UInt32) : Prop :=
  t.byParentDom.WellFormed ∧
  t.byParentDom.StampsBounded epoch ∧
  t.byLetKey.WellFormed ∧
  t.byLetKey.StampsBounded epoch ∧
  1 ≤ t.nextFVarId.toNat ∧
  t.nextFVarId.toNat ≤ t.maxFVars.toNat ∧
  t.fvarDom.size = t.maxFVars.toNat ∧
  t.fvarExpr.size = t.maxFVars.toNat ∧
  t.fvarParent.size = t.maxFVars.toNat ∧
  t.fvarLetVal.size = t.maxFVars.toNat ∧
  t.fvarOpenCnt.size = t.maxFVars.toNat ∧
  t.activeDepth.toNat ≤ t.activeCap.toNat ∧
  t.activeStack.size = t.activeCap.toNat ∧
  StrictlyAscending t ∧
  ActiveBounded t ∧
  ParentMonotone t

end ScopedFVarTable

end Ix.ConIx
