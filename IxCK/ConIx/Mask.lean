module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena

@[expose] public section

/-!
# 64-Bit Loose-`BVar` Support Masks & Non-Proof Argument Classifier (`IxCK.ConIx.Mask`)

Implements Multipliers (i) and (ii) of `ConIx-KHM` (`con-ix-06-design.md` §2.2):
1. **Split 64-bit `(bvarMaskLo, bvarMaskHi) : UInt32 × UInt32` loose-`BVar` support masks:**
   - Bit `k ∈ 0..31` in `lo`, bit `k - 32` (`k ∈ 32..62`) in `hi`, and **sticky
     overflow summary bit 31 of `hi` (overall bit 63)** for all `bvar ≥ 63`.
   - `downMask32` shifts inward across 1 binder while keeping bit 63 sticky AND
     shifting it down so `(lo &&& 1) == 0` **unconditionally** guarantees
     `¬ exprHasLooseBVar e 0` even under ≥ 64 binders!
   - 100% `.packed .w32` and `--nat-cells`-safe (zero `UInt64` bit-63 literals).
2. **Proof-blanking (`blankHandle = 1`) & Per-Constant `npMask` (`npMaskLo`, `npMaskHi`):**
   - `computePropFlagsForConst`: Phase-A syntactic `Sort`/`Prop` classification
     (`pflagNeverProp`, `pflagTypeNeverZero`, `pflagAlwaysProp`, `pflagTypeAlwaysZero`).
   - `isPropType` / `isAlwaysPropType`: decides when a binder domain is syntactically
     guaranteed to inhabit `Prop` (`Sort 0`) under every universe assignment.
   - `computeNonProofMask`: peels up to 63 `∀` domains of a constant's closed type,
     clearing bit `j` to `0` (proof slot) iff domain `A_j` is `AlwaysProp` AND depends
     only on preceding non-proof (`1`-bit) binders (with bit 63 always sticky `1`).
   - `blankProofArg`: canonicalizes `0`-bit closed `isProofFast` arguments to
     `blankHandle = 1` for proof-irrelevant memoization.
3. **Specification hooks (`exprHasLooseBVar`, `BVarMaskInv`, `NonProofMaskSpec`, `FillBlankSpec`)**
   for Track 3 (`IxCK.ConIx.Verify.{BVarMask,NonProofMask}`).
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Expr)

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Split 64-bit `(lo, hi)` Loose-`BVar` Support Masks -/

/-- Bit 31 of `bvarMaskHi` (overall bit 63): sticky overflow summary for `bvar ≥ 63`. -/
def bvarOverflowBit32 : UInt32 := 0x80000000

/-- Empty mask (closed term: zero loose `bvar`s). -/
@[inline] def emptyMask32 : UInt32 × UInt32 := (0, 0)

/-- Single `bvar idx` mask (`idx < 32` in `lo`, `32 ≤ idx < 63` in `hi`, `idx ≥ 63` sticky bit 63). -/
@[inline] def bvarSingleMask32 (idx : Nat) : UInt32 × UInt32 :=
  singleBVarMask32 idx

/-- Bitwise union of two split 64-bit support masks. -/
@[inline] def orMask32 (lo1 hi1 lo2 hi2 : UInt32) : UInt32 × UInt32 :=
  (lo1 ||| lo2, hi1 ||| hi2)

/-- Shift a 64-bit `(lo, hi)` loose-`bvar` mask outward across 1 binder,
keeping bit 31 of `hi` (overall bit 63 = `bvar ≥ 63`) sticky! -/
@[inline] def downMask32 (lo hi : UInt32) : UInt32 × UInt32 :=
  let lo' := (lo >>> (1 : UInt32)) ||| ((hi &&& (1 : UInt32)) <<< (31 : UInt32))
  let hi' := (hi >>> (1 : UInt32)) ||| (hi &&& bvarOverflowBit32)
  (lo', hi')

/-- Exact definitional agreement with `Arena.shiftBinderMask32` (for Track 3). -/
theorem downMask32_eq_shiftBinderMask32 : downMask32 = shiftBinderMask32 := rfl

/-- Shift a 64-bit `(lo, hi)` support mask across `n` nested binders (sticky bit 63). -/
def downMaskN32Loop : Nat → UInt32 → UInt32 → UInt32 × UInt32
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    let (lo', hi') := downMask32 lo hi
    downMaskN32Loop n lo' hi'

@[inline] def downMaskN32 (n : Nat) (lo hi : UInt32) : UInt32 × UInt32 :=
  if Nat.beq n 0 then (lo, hi)
  else if Nat.ble 64 n then
    if (hi &&& bvarOverflowBit32) != (0 : UInt32) then ((0xFFFFFFFF : UInt32), (0xFFFFFFFF : UInt32))
    else (0, 0)
  else downMaskN32Loop n lo hi

/-- O(1) closedness test: `(lo ||| hi) == 0` implies zero loose `bvar`s. -/
@[inline] def maskIsClosed (lo hi : UInt32) : Bool :=
  (lo ||| hi) == (0 : UInt32)

/-- O(1) unused-argument test: `(lo &&& 1) == 0` unconditionally guarantees `¬ hasLooseBVar 0`! -/
@[inline] def maskUsesBVar0 (lo : UInt32) : Bool :=
  (lo &&& (1 : UInt32)) != (0 : UInt32)

/-- Whether sticky overflow bit 63 (`bvar ≥ 63`) is set. -/
@[inline] def maskHasOverflow (hi : UInt32) : Bool :=
  (hi &&& bvarOverflowBit32) != (0 : UInt32)

/-- Test whether bit `min k 63` is set in `(lo, hi)`. -/
@[inline] def maskTestBit (lo hi : UInt32) (k : Nat) : Bool :=
  if Nat.blt k 32 then
    (lo &&& ((1 : UInt32) <<< UInt32.ofNat k)) != (0 : UInt32)
  else if Nat.blt k 63 then
    (hi &&& ((1 : UInt32) <<< UInt32.ofNat (k - 32))) != (0 : UInt32)
  else
    (hi &&& bvarOverflowBit32) != (0 : UInt32)

/-- Clear bit `k` (`k < 63`) in `(lo, hi)` (bit 63 is never cleared). -/
@[inline] def maskClearBit (lo hi : UInt32) (k : Nat) : UInt32 × UInt32 :=
  if Nat.blt k 32 then
    (lo &&& (((1 : UInt32) <<< UInt32.ofNat k) ^^^ (0xFFFFFFFF : UInt32)), hi)
  else if Nat.blt k 63 then
    (lo, hi &&& (((1 : UInt32) <<< UInt32.ofNat (k - 32)) ^^^ (0xFFFFFFFF : UInt32)))
  else (lo, hi)

/-- Check `(subLo, subHi) ⊆ (supLo, supHi)` bitwise. -/
@[inline] def maskIsSubset (subLo subHi supLo supHi : UInt32) : Bool :=
  (subLo &&& supLo) == subLo && (subHi &&& supHi) == subHi

/-- Check whether `e` is closed (`maskIsClosed`) in `ConIxArena`. -/
@[inline] def exprMaskClosed (a : ConIxArena) (e : ExprId) : Bool :=
  maskIsClosed (a.exprMaskLo e) (a.exprMaskHi e)

/-- Check whether `e` uses `bvar 0` in `ConIxArena`. -/
@[inline] def exprUsesBVar0 (a : ConIxArena) (e : ExprId) : Bool :=
  maskUsesBVar0 (a.exprMaskLo e)

/-- Pure syntactic loose-`BVar` predicate on `Ix.Kernel.Expr md` (specification for `BVarMaskInv`). -/
def exprHasLooseBVar {md : Ix.Kernel.Mode} : Expr md → Nat → Bool
  | .bvar i, k => Nat.beq i k
  | .fvar _ _, _ => false
  | .sort _, _ => false
  | .const _ _, _ => false
  | .lit _, _ => false
  | .app f a, k => exprHasLooseBVar f k || exprHasLooseBVar a k
  | .lam ty body _, k => exprHasLooseBVar ty k || exprHasLooseBVar body (k + 1)
  | .forallE ty body _, k => exprHasLooseBVar ty k || exprHasLooseBVar body (k + 1)
  | .letE ty val body _, k =>
    exprHasLooseBVar ty k || exprHasLooseBVar val k || exprHasLooseBVar body (k + 1)
  | .proj _ _ e, k => exprHasLooseBVar e k

/-- Formal 64-bit loose-`BVar` support mask invariant (`con-ix-06-design.md` §2.2,
proved by Track 3 in `IxCK.ConIx.Verify.BVarMask`). -/
def BVarMaskInv (e : Expr .anon) (lo hi : UInt32) : Prop :=
  ∀ k : Nat, exprHasLooseBVar e k = true →
    if k < 32 then (lo &&& ((1 : UInt32) <<< UInt32.ofNat k)) ≠ (0 : UInt32)
    else if k < 63 then (hi &&& ((1 : UInt32) <<< UInt32.ofNat (k - 32))) ≠ (0 : UInt32)
    else (hi &&& bvarOverflowBit32) ≠ (0 : UInt32)

/-! ## Phase-A Prop / Type-Sort Classification & Per-Constant `npMask` -/

/-- Peel syntactic `etagForallE` binders in `EnvExprSoA`, returning `(residualBody, count)`. -/
def peelEnvForallsLoop (ea : EnvExprSoA) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if infoTag (ea.infoAt e) == etagForallE then
      peelEnvForallsLoop ea fuel (ea.arg1At e) (n + 1)
    else (e, n)

/-- Unwind syntactic `etagApp` spine in `EnvExprSoA`, returning `(headExpr, numArgs)`. -/
def unwindEnvAppLoop (ea : EnvExprSoA) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if infoTag (ea.infoAt e) == etagApp then
      unwindEnvAppLoop ea fuel (ea.arg0At e) (n + 1)
    else (e, n)

/-- Number of universe levels attached to an `EnvExprSoA` constant node. -/
@[inline] def envConstLvlCount (ea : EnvExprSoA) (e : ExprId) : Nat :=
  let t := infoTag (ea.infoAt e)
  if t == etagConst0 then 0
  else if t == etagConst1 then 1
  else if t == etagConst then lvlSliceLen (ea.arg1At e)
  else 0

/-- Syntactically check whether an `EnvExprSoA` type expression `e` is guaranteed to
have sort `Prop` (`Sort 0`) under EVERY universe assignment.

Sound conservative rules (any unknown / polymorphic case returns `false`):
1. `e = ∀ _, B`: guaranteed `Prop` iff `pwCode == pwCodeAlways`, OR recursively `B` is `isAlwaysPropType`.
2. `e = I.{us} a_0 ... a_{s-1}`: guaranteed `Prop` iff `ConstSoA[I]` has `pflagTypeAlwaysZero`
   at exact arity `s == typeArity(I)` and level count `|us| == numLvls(I)`. -/
def isAlwaysPropType (env : ConIxEnv) : Nat → ExprId → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let inf := env.exprs.infoAt e
    let t := infoTag inf
    if t == etagForallE then
      if infoPwCode inf == pwCodeAlways then true
      else isAlwaysPropType env fuel (env.exprs.arg1At e)
    else if t == etagSort then false
    else
      let (head, nArgs) := unwindEnvAppLoop env.exprs 256 e 0
      let ht := infoTag (env.exprs.infoAt head)
      if isConstTag ht then
        let cid := env.exprs.arg0At head
        if Nat.blt cid.toNat env.consts.size then
          let m0 := env.consts.meta0At cid
          let pf := cmetaPropFlags m0
          let ar := cmetaTypeArity m0
          if (pf &&& pflagTypeAlwaysZero) != (0 : UInt32) &&
              ar != (0xFFFF : UInt32) &&
              Nat.beq nArgs ar.toNat &&
              Nat.beq (envConstLvlCount env.exprs head) (cmetaNumLvls m0).toNat then
            true
          else false
        else false
      else false

/-- Alias matching design spec naming (`isPropType`). -/
@[inline] def isPropType (env : ConIxEnv) (e : ExprId) : Bool :=
  isAlwaysPropType env 64 e

/-- Peel syntactic `etagForallE` binders whose `pwCode == pwCodeNever`, matching
`Ix.Kernel.Expr.peelNeverPis` (`PropRead.lean:45`). -/
def peelEnvNeverPisLoop (ea : EnvExprSoA) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    let inf := ea.infoAt e
    if infoTag inf == etagForallE && infoPwCode inf == pwCodeNever then
      peelEnvNeverPisLoop ea fuel (ea.arg1At e) (n + 1)
    else (e, n)

/-- Exact syntactic `typeSortPW = some (.ifAllZero [])` test on `EnvExprSoA` (`PropRead.lean:94`). -/
def isTypeSortPropEnv (env : ConIxEnv) (e : ExprId) : Bool :=
  let inf := env.exprs.infoAt e
  let t := infoTag inf
  if t == etagForallE then infoPwCode inf == pwCodeAlways
  else if t == etagSort then false
  else
    let (head, nArgs) := unwindEnvAppLoop env.exprs 256 e 0
    let ht := infoTag (env.exprs.infoAt head)
    if isConstTag ht then
      let cid := env.exprs.arg0At head
      if Nat.blt cid.toNat env.consts.size then
        let m0 := env.consts.meta0At cid
        let pf := cmetaPropFlags m0
        let ar := cmetaTypeArity m0
        (pf &&& pflagTypeAlwaysZero) != (0 : UInt32) &&
          ar != (0xFFFF : UInt32) &&
          Nat.beq nArgs ar.toNat &&
          Nat.beq (envConstLvlCount env.exprs head) (cmetaNumLvls m0).toNat
      else false
    else false

/-- Unwind syntactic `etagApp` spine in `ConIxArena`, returning `(headExpr, numArgs)`. -/
def unwindArenaAppLoop (a : ConIxArena) : Nat → ExprId → Nat → ExprId × Nat
  | 0, e, n => (e, n)
  | fuel + 1, e, n =>
    if a.exprTag e == etagApp then
      unwindArenaAppLoop a fuel (a.exprArg0 e) (n + 1)
    else (e, n)

/-- Exact syntactic `typeSortPW = some (.ifAllZero [])` test on `ConIxArena` (`PropRead.lean:94`). -/
def isTypeSortPropArena (a : ConIxArena) (e : ExprId) : Bool :=
  let t := a.exprTag e
  if t == etagForallE then a.exprPwCode e == pwCodeAlways
  else if t == etagSort then false
  else
    let (head, nArgs) := unwindArenaAppLoop a 256 e 0
    let ht := a.exprTag head
    if isConstTag ht then
      let cid := a.exprArg0 head
      if Nat.blt cid.toNat a.env.consts.size then
        let m0 := a.env.consts.meta0At cid
        let pf := cmetaPropFlags m0
        let ar := cmetaTypeArity m0
        (pf &&& pflagTypeAlwaysZero) != (0 : UInt32) &&
          ar != (0xFFFF : UInt32) &&
          Nat.beq nArgs ar.toNat &&
          Nat.beq (a.exprConstLvlCount head) (cmetaNumLvls m0).toNat
      else false
    else false

/-- Compute Phase-A `(propFlags, typeArity)` for a constant of kind `kind` and closed
type `typeId` (`resSort` is used for `ckindInd` when `typeId` is not a direct `Sort`-telescope).
Matches `Ix.Kernel.PropRead.{headTypePW,typeSortPW,headProofPW}` syntactically! -/
def computePropFlagsForConst (env : ConIxEnv) (kind : UInt32) (typeId : ExprId)
    (resSort : LevelId := (0 : UInt32)) : UInt32 × UInt32 :=
  if kind == ckindEmpty then (0, 0xFFFF)
  else if isTypeSortPropEnv env typeId then (pflagAlwaysProp, 0xFFFF)
  else
    let (body, numPis) := peelEnvNeverPisLoop env.exprs 256 typeId 0
    if infoTag (env.exprs.infoAt body) == etagSort then
      let u := (env.exprs.arg0At body).toNat
      let ar := if Nat.blt numPis 65535 then UInt32.ofNat numPis else (0xFFFF : UInt32)
      if env.levels.isAlwaysZeroAt u then
        (pflagNeverProp ||| pflagTypeAlwaysZero, ar)
      else if env.levels.isNeverZeroAt u then
        (pflagNeverProp ||| pflagTypeNeverZero, ar)
      else
        (pflagNeverProp, ar)
    else if kind == ckindInd then
      if env.levels.isNeverZeroAt resSort.toNat then
        (pflagNeverProp ||| pflagTypeNeverZero, 0xFFFF)
      else if env.levels.isAlwaysZeroAt resSort.toNat then
        (pflagNeverProp ||| pflagTypeAlwaysZero, 0xFFFF)
      else
        (pflagNeverProp, 0xFFFF)
    else
      let (head, nArgs) := unwindEnvAppLoop env.exprs 256 body 0
      let ht := infoTag (env.exprs.infoAt head)
      if isConstTag ht then
        let hcid := env.exprs.arg0At head
        if Nat.blt hcid.toNat env.consts.size then
          let hm0 := env.consts.meta0At hcid
          let har := cmetaTypeArity hm0
          let hpf := cmetaPropFlags hm0
          if har != (0xFFFF : UInt32) &&
              Nat.beq nArgs har.toNat &&
              Nat.beq (envConstLvlCount env.exprs head) (cmetaNumLvls hm0).toNat then
            if (hpf &&& pflagTypeNeverZero) != (0 : UInt32) then
              (pflagNeverProp, 0xFFFF)
            else (0, 0xFFFF)
          else (0, 0xFFFF)
        else (0, 0xFFFF)
      else (0, 0xFFFF)

/-- Check that every loose `bvar m` occurring in domain `A_j` (at binder index `j < 63`)
is in bounds (`m < j`), has no bit-63 overflow, and refers to a preceding **non-proof**
binder (`j - 1 - m` has bit `1` in `(accNpLo, accNpHi)`). -/
def domainDependsOnlyOnNonProofLoop (domLo domHi accNpLo accNpHi : UInt32) (j : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, m =>
    if Nat.ble j m then true
    else if maskTestBit domLo domHi m then
      let prevIdx := j - 1 - m
      if maskTestBit accNpLo accNpHi prevIdx then
        domainDependsOnlyOnNonProofLoop domLo domHi accNpLo accNpHi j rem (m + 1)
      else false
    else
      domainDependsOnlyOnNonProofLoop domLo domHi accNpLo accNpHi j rem (m + 1)

def domainDependsOnlyOnNonProof (domLo domHi accNpLo accNpHi : UInt32) (bvarBound : UInt32)
    (j : Nat) : Bool :=
  if maskHasOverflow domHi || !Nat.ble bvarBound.toNat j then false
  else domainDependsOnlyOnNonProofLoop domLo domHi accNpLo accNpHi j j 0

/-- Phase-A per-constant non-proof argument bitmask classifier (`con-ix-06-design.md` §2.2).
Peels up to 63 `∀` domains `A_0 ... A_{k-1}` of closed constant type `typeId`:
* Clears bit `j ∈ [0, 63)` to `0` (proof slot: skip comparison / blank to `blankHandle = 1`)
  iff `A_j` is `isAlwaysPropType` AND depends only on preceding `1`-bit non-proof binders.
* Leaves bit `j` as `1` (must compare) otherwise; bit 63 (`0x8000_0000` in `hi`) is ALWAYS `1`. -/
def computeNonProofMaskLoop (env : ConIxEnv) :
    Nat → ExprId → Nat → UInt32 → UInt32 → UInt32 × UInt32
  | 0, _, _, accLo, accHi => (accLo, accHi ||| bvarOverflowBit32)
  | rem + 1, curTy, j, accLo, accHi =>
    if Nat.ble 63 j then (accLo, accHi ||| bvarOverflowBit32)
    else if infoTag (env.exprs.infoAt curTy) != etagForallE then
      (accLo, accHi ||| bvarOverflowBit32)
    else
      let domTy := env.exprs.arg0At curTy
      let body := env.exprs.arg1At curTy
      let domLo := env.exprs.maskLoAt domTy
      let domHi := env.exprs.maskHiAt domTy
      let domBvb := infoBVarBound (env.exprs.infoAt domTy)
      let isProofSlot :=
        domainDependsOnlyOnNonProof domLo domHi accLo accHi domBvb j &&
        isAlwaysPropType env 64 domTy
      let (nextLo, nextHi) :=
        if isProofSlot then maskClearBit accLo accHi j
        else (accLo, accHi)
      computeNonProofMaskLoop env rem body (j + 1) nextLo nextHi

def computeNonProofMask (env : ConIxEnv) (typeId : ExprId) : UInt32 × UInt32 :=
  computeNonProofMaskLoop env 63 typeId 0 (0xFFFFFFFF : UInt32) (0xFFFFFFFF : UInt32)

/-- Whether argument `argIdx` of a constant with mask `(npLo, npHi)` must be compared.
Returns `true` unconditionally for `argIdx ≥ 63` (sticky bit 63). -/
@[inline] def npMaskShouldCompare (npLo npHi : UInt32) (argIdx : Nat) : Bool :=
  maskTestBit npLo npHi argIdx

/-- O(1) check whether `e` is definitely a proof (`blankHandle = 1`, `isProofFastBit = 1`
on `const`/`fvar`/`app`, or unapplied `λ` with `pwCodeAlways`), matching `Ix.Kernel.isProofFast`! -/
@[inline] def isProofFastExpr (a : ConIxArena) (e : ExprId) : Bool :=
  e == blankHandle || a.exprIsProofFast e ||
    (a.exprTag e == etagLam && a.exprPwCode e == pwCodeAlways)

/-- Canonicalize an argument at slot `argIdx` of a constant spine for proof-blanked
memoization (`soulgem` `Val.blank = 1`): replaces `arg` with `blankHandle = 1` iff
`npMask` marks `argIdx` as a proof slot (`0`-bit), `arg` is `isProofFast`, and `arg`
is `bvar`-closed (`bvarBound == 0`). -/
@[inline] def blankProofArg (a : ConIxArena) (npLo npHi : UInt32) (argIdx : Nat) (arg : ExprId) :
    ExprId :=
  if !npMaskShouldCompare npLo npHi argIdx &&
      isProofFastExpr a arg &&
      a.exprBVarBound arg == (0 : UInt32) then
    blankHandle
  else arg

/-- High-level Phase-A constant installer that automatically computes `propFlags`,
`typeArity`, `npMaskLo`, and `npMaskHi`, enforces the `thm`/`opaque` `valOrOff = 0`
fence, and records `constKeys[cid]`. -/
def installConstWithMasks (env : ConIxEnv) (cid : ConstId) (key : Ix.Kernel.Key .anon)
    (kind hintKind : UInt32) (canUnfold : Bool) (numLvls : UInt32)
    (typeId valId aux0 aux1 declLimit maxDepKey capsSnap : UInt32)
    (resSort : LevelId := (0 : UInt32)) : ConIxEnv :=
  let (pf, tar) := computePropFlagsForConst env kind typeId resSort
  let (npLo, npHi) := computeNonProofMask env typeId
  let m0 := packConstMeta0 kind hintKind canUnfold pf numLvls tar
  let env1 := env.setConstKey cid key
  let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
  let cs' := consts.setEntry cid m0 typeId valId aux0 aux1 declLimit npLo npHi maxDepKey capsSnap
  ⟨levels, exprs, cs', recRules, projTbls, tasks, constKeys, failed⟩

/-! ## Specification Hooks for Track 3 (`IxCK.ConIx.Verify.NonProofMask`) -/

/-- Pure structural invariant of `(npLo, npHi)` for Track 3: sticky bit 63 is set, and
any `0`-bit `j < 63` corresponds to a proof slot in the constant's telescope. -/
def NonProofMaskSpec (env : ConIxEnv) (cid : ConstId) (npLo npHi : UInt32) : Prop :=
  (npHi &&& bvarOverflowBit32) ≠ (0 : UInt32) ∧
  (npLo, npHi) = computeNonProofMask env (env.consts.typeIdAt cid)

/-- Pure proof-blanking invariant for Track 3 (`FillBlankInv`): if `blankProofArg`
replaces `arg` by `blankHandle`, then `arg` is `isProofFast` and `bvar`-closed. -/
def FillBlankSpec (a : ConIxArena) (npLo npHi : UInt32) (argIdx : Nat) (arg : ExprId) : Prop :=
  blankProofArg a npLo npHi argIdx arg = blankHandle →
    arg = blankHandle ∨
      (npMaskShouldCompare npLo npHi argIdx = false ∧
       isProofFastExpr a arg = true ∧
       a.exprBVarBound arg = (0 : UInt32))

end Ix.ConIx
