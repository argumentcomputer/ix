module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask

@[expose] public section

/-!
# Active Proof-Blanking (`blankHandle = 1`) & Non-Proof Argument Masks (`IxCK.ConIx.ProofBlank`)

Wave-2 Multiplier (i) for `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
* **Static & Call-Site 64-Bit Split `(lo, hi)` `.packed .w32` Non-Proof Masks:**
  - `NonProofMaskTable`: compact `.packed .w32` per-constant `(maskLo, maskHi)` table
    built over `ConIxEnv` with sticky bit 63 (`bvarOverflowBit32`) unconditionally set.
  - `pwCodeSubstConstArena` & `computeCallSiteNonProofMask`: extends `Mask.computeNonProofMask`
    to **universe-polymorphic `Prop`-instantiated eliminators** (`Eq.rec.{0}`, `Or.rec.{0}`,
    `Acc.rec.{0}`, `And.rec.{0}`, `Exists.rec.{0}`) whose binder domain `pwCode` instantiates
    to `pwCodeAlways` at the call site's universe levels!
* **Prefix-Visible `isProofFast` Gate (`checkProofFastVisibleArena`):**
  - Verifies `isProofFastExpr a e` while enforcing `declLimit < taskLimit` and tracking
    exact `reqLim` so out-of-order namespace-scheduled cache entries never poison earlier tasks.
* **Active `blankHandle = 1` Spine & Memo Canonicalization (`canonicalizeConstSpine`,
  `canonicalizeExprForMemo`, `packBlankedDefEqKey`):**
  - Replaces closed, prefix-visible `isProofFast` arguments sitting in `0`-bit proof slots
    with `blankHandle = 1` inside constant application spines, allocating zero scratch nodes
    when no argument blanks.
  - Soundness proved in `IxCK.ConIx.Verify.ProofBlankSound` strictly via `Ix.Kernel.Rules.DefEq`
    (`DefEq.{refl, app, const, proofFast, proofIrrel}`) with **zero unrestricted `DefEq.trans`**!
* Pure total `Nat`-fueled definitions: zero `modelModule` imports, zero `Std.HashMap`,
  zero `String`, zero `USize`, zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

local instance (priority := high) instBEqU8PB : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32PB : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64PB : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatPB : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolPB : BEq Bool := ⟨beqBool⟩

/-! ## Compact `.packed .w32` Per-Constant Non-Proof Mask Table -/

/-- Compact `.packed .w32` split 64-bit `(lo, hi)` non-proof mask table indexed by `ConstId`.
Bit `j < 63` = `0` means argument `j` is a provably `Prop`-typed proof slot (eligible for
proof-blanking to `blankHandle = 1` and comparison skipping); bit 63 (`0x80000000` in `hi`)
is unconditionally sticky `1`. -/
structure NonProofMaskTable where
  maskLo : Array UInt32
  maskHi : Array UInt32
  deriving Inhabited

namespace NonProofMaskTable

@[inline] def size (t : NonProofMaskTable) : Nat := t.maskLo.size

@[inline] def getLo (t : NonProofMaskTable) (cid : ConstId) : UInt32 :=
  (t.maskLo.getD cid.toNat (0xFFFFFFFF : UInt32)) ||| (0 : UInt32)

@[inline] def getHi (t : NonProofMaskTable) (cid : ConstId) : UInt32 :=
  ((t.maskHi.getD cid.toNat (0xFFFFFFFF : UInt32)) ||| bvarOverflowBit32)

@[inline] def shouldCompare (t : NonProofMaskTable) (cid : ConstId) (argIdx : Nat) : Bool :=
  npMaskShouldCompare (t.getLo cid) (t.getHi cid) argIdx

def buildLoop (env : ConIxEnv) (n : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32 → NonProofMaskTable
  | 0, _, los, his => ⟨los, his⟩
  | rem + 1, i, los, his =>
    if Nat.ble n i then ⟨los, his⟩
    else
      let cid := UInt32.ofNat i
      let m0 := env.consts.meta0At cid
      let (lo, hi) :=
        if cmetaKind m0 == ckindEmpty then ((0xFFFFFFFF : UInt32), (0xFFFFFFFF : UInt32))
        else computeNonProofMask env (env.consts.typeIdAt cid)
      buildLoop env n rem (i + 1) (los.push lo) (his.push (hi ||| bvarOverflowBit32))

/-- Batch-compute `(maskLo, maskHi)` for every constant in `env.consts`. -/
def build (env : ConIxEnv) : NonProofMaskTable :=
  let n := env.consts.size
  buildLoop env n n 0 (envEmptyU32 n) (envEmptyU32 n)

end NonProofMaskTable

/-! ## Call-Site Universe-Polymorphic Non-Proof Mask Refinement -/

/-- Instantiate an 8-bit `pwCode` using the universe levels attached to constant node `head`
on `ConIxArena` (handles `pwCodeNever`, `pwCodeAlways`, 1-param, and 2-param codes). -/
def pwCodeSubstConstArena (a : ConIxArena) (head pw : UInt32) : UInt32 :=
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

/-- Check whether binder domain `domTy` of constant `head`'s type is guaranteed to inhabit
`Prop` (`Sort 0`) at `head`'s concrete universe levels:
1. Monomorphically `isTypeSortPropArena a domTy = true`, OR
2. `domTy` is a `∀`-type whose `pwCode` instantiates under `head`'s levels to `pwCodeAlways`. -/
@[inline] def isCallSitePropDom (a : ConIxArena) (head domTy : ExprId) : Bool :=
  if isTypeSortPropArena a domTy then true
  else if a.exprTag domTy == etagForallE then
    pwCodeSubstConstArena a head (a.exprPwCode domTy) == pwCodeAlways
  else false

/-- Walk up to `rem` (`≤ 63`) `∀` binders of `curTy` refining `(accLo, accHi)` at call site
`head` (keeping bit 63 sticky `1` and preserving all preceding dependency checks). -/
def computeCallSiteMaskLoop (a : ConIxArena) (head : ExprId) :
    Nat → ExprId → Nat → UInt32 → UInt32 → UInt32 × UInt32
  | 0, _, _, accLo, accHi => (accLo, accHi ||| bvarOverflowBit32)
  | rem + 1, curTy, j, accLo, accHi =>
    if Nat.ble 63 j then (accLo, accHi ||| bvarOverflowBit32)
    else if a.exprTag curTy != etagForallE then
      (accLo, accHi ||| bvarOverflowBit32)
    else
      let domTy := a.exprArg0 curTy
      let body := a.exprArg1 curTy
      let (nextLo, nextHi) :=
        if !npMaskShouldCompare accLo accHi j then (accLo, accHi)
        else
          let domLo := a.exprMaskLo domTy
          let domHi := a.exprMaskHi domTy
          let domBvb := a.exprBVarBound domTy
          if domainDependsOnlyOnNonProof domLo domHi accLo accHi domBvb j &&
              isCallSitePropDom a head domTy then
            maskClearBit accLo accHi j
          else (accLo, accHi)
      computeCallSiteMaskLoop a head rem body (j + 1) nextLo nextHi

/-- Compute the split 64-bit `(npLo, npHi)` non-proof argument mask for constant application
head `head = c.{us}`:
* O(1) read of Phase-A `(npMaskLoAt cid, npMaskHiAt cid)` when `head` has `0` universe levels;
* Refines polymorphic `Prop`-instantiated slots (e.g., `Eq.rec.{0}`, `Or.rec.{0}`, `Acc.rec.{0}`)
  when `head` carries universe levels.
Bit 63 (`bvarOverflowBit32`) is unconditionally `1`. -/
def computeCallSiteNonProofMask (a : ConIxArena) (head : ExprId) : UInt32 × UInt32 :=
  if !isConstTag (a.exprTag head) then ((0xFFFFFFFF : UInt32), (0xFFFFFFFF : UInt32))
  else
    let cid := a.exprArg0 head
    let cs := a.env.consts
    if !Nat.blt cid.toNat cs.size then ((0xFFFFFFFF : UInt32), (0xFFFFFFFF : UInt32))
    else
      let baseLo := cs.npMaskLoAt cid
      let baseHi := cs.npMaskHiAt cid ||| bvarOverflowBit32
      let m0 := cs.meta0At cid
      let nLvls := a.exprConstLvlCount head
      if Nat.beq nLvls 0 || !Nat.beq nLvls (cmetaNumLvls m0).toNat then
        (baseLo, baseHi)
      else
        let rawTy := cs.typeIdAt cid
        if rawTy == nullHandle then (baseLo, baseHi)
        else computeCallSiteMaskLoop a head 63 rawTy 0 baseLo baseHi

/-! ## Prefix-Visible `isProofFast` Gate & Active `blankHandle = 1` Canonicalizer -/

/-- Result of checking prefix-visible `isProofFast` on an arena handle. -/
structure ProofFastVisRes where
  isProof : Bool
  reqLim  : UInt32
  deriving Inhabited

/-- Prefix-visibility and `reqLim` gate for `DefEq.proofFast` directly over `ConIxArena`:
* `blankHandle = 1` → `(true, 0)`.
* `etagLam` with `pwCodeAlways` → `(true, 0)`.
* `etagFVar` whose domain is `etagForallE` with `pwCodeAlways` → `(true, 0)`,
  or whose domain is headed by a visible constant `dcid` → `(true, declLimit(dcid) + 1)`.
* Constant-headed term (`const` or `app` spine) with visible `cid` → `(true, declLimit(cid) + 1)`.
* Anything else (or `!isProofFastExpr a e`) → `(false, 0)`. -/
def checkProofFastVisibleArena (a : ConIxArena) (taskLimit : UInt32) (e : ExprId) :
    ProofFastVisRes :=
  if e == blankHandle then ⟨true, (0 : UInt32)⟩
  else if !isProofFastExpr a e then ⟨false, (0 : UInt32)⟩
  else if a.exprTag e == etagLam then ⟨true, (0 : UInt32)⟩
  else
    let (h, _) := unwindArenaAppLoop a 256 e 0
    let ht := a.exprTag h
    if ht == etagFVar then
      let dom := a.exprArg1 h
      let dt := a.exprTag dom
      if dt == etagForallE && a.exprPwCode dom == pwCodeAlways then
        ⟨true, (0 : UInt32)⟩
      else
        let (dh, _) := unwindArenaAppLoop a 256 dom 0
        if isConstTag (a.exprTag dh) then
          let dcid := a.exprArg0 dh
          let cs := a.env.consts
          if cs.isVisibleAt dcid taskLimit then
            ⟨true, cs.declLimitAt dcid + (1 : UInt32)⟩
          else ⟨false, (0 : UInt32)⟩
        else ⟨false, (0 : UInt32)⟩
    else if isConstTag ht then
      let cid := a.exprArg0 h
      let cs := a.env.consts
      if cs.isVisibleAt cid taskLimit then
        ⟨true, cs.declLimitAt cid + (1 : UInt32)⟩
      else ⟨false, (0 : UInt32)⟩
    else ⟨false, (0 : UInt32)⟩

/-- Result of blanking one argument or canonicalizing an expression. -/
structure BlankExprRes where
  arena  : ConIxArena
  expr   : ExprId
  reqLim : UInt32
  changed : Bool
  deriving Inhabited

/-- Blank a single argument `arg` at slot `argIdx` under mask `(npLo, npHi)` to `blankHandle = 1`
iff `!npMaskShouldCompare npLo npHi argIdx`, `arg` is `bvar`-closed (`exprMaskClosed`),
and `checkProofFastVisibleArena a taskLimit arg` succeeds!
Zero arena allocation! -/
@[inline] def blankProofArgVisible (a : ConIxArena) (taskLimit npLo npHi : UInt32)
    (argIdx : Nat) (arg : ExprId) : ExprId × UInt32 × Bool :=
  if arg == blankHandle then (blankHandle, (0 : UInt32), false)
  else if !npMaskShouldCompare npLo npHi argIdx && exprMaskClosed a arg then
    let r := checkProofFastVisibleArena a taskLimit arg
    if r.isProof then (blankHandle, r.reqLim, true)
    else (arg, (0 : UInt32), false)
  else (arg, (0 : UInt32), false)

/-- Collect the argument spine of `e` in left-to-right order (reversed accumulator) up to `fuel` apps. -/
def collectAppSpineRevLoop (a : ConIxArena) :
    Nat → ExprId → List ExprId → ExprId × List ExprId × Bool
  | 0, e, acc => (e, acc, false)
  | fuel + 1, e, acc =>
    if a.exprTag e == etagApp then
      collectAppSpineRevLoop a fuel (a.exprArg0 e) (a.exprArg1 e :: acc)
    else (e, acc, true)

/-- Level-0 spine blanker: replaces `0`-bit closed visible `isProofFast` arguments with
`blankHandle = 1` (100% first-order, structurally recursive on `args : List ExprId`). -/
def blankSpineArgsFlat (taskLimit epoch npLo npHi : UInt32) :
    Nat → ConIxArena → ExprId → List ExprId → UInt32 → Bool → BlankExprRes
  | _, a, acc, [], reqLim, chg => ⟨a, acc, reqLim, chg⟩
  | idx, a, acc, arg :: rest, reqLim, chg =>
    let (bArg, rLim1, chg1) := blankProofArgVisible a taskLimit npLo npHi idx arg
    let nextArg := if chg1 then bArg else arg
    let nextLim := if chg1 then u32Max reqLim rLim1 else reqLim
    let nextChg := chg || chg1
    if isSentinel32 nextArg then ⟨a, fallbackSentinel32, reqLim, true⟩
    else
      let (a1, acc1) := a.mkApp acc nextArg epoch
      if isSentinel32 acc1 then ⟨a1, fallbackSentinel32, reqLim, true⟩
      else blankSpineArgsFlat taskLimit epoch npLo npHi (idx + 1) a1 acc1 rest nextLim nextChg

/-- Depth-1 canonicalizer: blanks `0`-bit closed visible `isProofFast` arguments of one
constant-headed application spine `c.{us} a_0 ... a_{k-1}` (zero allocations if unchanged). -/
def canonicalizeExprFlat (a : ConIxArena) (taskLimit epoch : UInt32) (e : ExprId) : BlankExprRes :=
  if !isValidHandle32 e || e == blankHandle then ⟨a, e, (0 : UInt32), false⟩
  else if a.exprTag e != etagApp then ⟨a, e, (0 : UInt32), false⟩
  else
    let (head, args, okUnw) := collectAppSpineRevLoop a 256 e []
    if !okUnw || !isConstTag (a.exprTag head) then
      ⟨a, e, (0 : UInt32), false⟩
    else
      let (npLo, npHi) := computeCallSiteNonProofMask a head
      let res := blankSpineArgsFlat taskLimit epoch npLo npHi 0 a head args (0 : UInt32) false
      if isSentinel32 res.expr then ⟨res.arena, e, (0 : UInt32), false⟩
      else if !res.changed then ⟨a, e, (0 : UInt32), false⟩
      else res

/-- Level-1 spine blanker: blanks `0`-bit proof arguments AND recursively applies
`canonicalizeExprFlat` to `1`-bit sub-arguments (100% first-order, structurally recursive). -/
def blankSpineArgsRec (taskLimit epoch npLo npHi : UInt32) :
    Nat → ConIxArena → ExprId → List ExprId → UInt32 → Bool → BlankExprRes
  | _, a, acc, [], reqLim, chg => ⟨a, acc, reqLim, chg⟩
  | idx, a, acc, arg :: rest, reqLim, chg =>
    let (bArg, rLim1, chg1) := blankProofArgVisible a taskLimit npLo npHi idx arg
    if chg1 then
      let (a1, acc1) := a.mkApp acc bArg epoch
      if isSentinel32 acc1 then ⟨a1, fallbackSentinel32, reqLim, true⟩
      else
        blankSpineArgsRec taskLimit epoch npLo npHi (idx + 1) a1 acc1 rest (u32Max reqLim rLim1) true
    else
      let subRes : BlankExprRes :=
        if npMaskShouldCompare npLo npHi idx then
          canonicalizeExprFlat a taskLimit epoch arg
        else ⟨a, arg, (0 : UInt32), false⟩
      if isSentinel32 subRes.expr then ⟨subRes.arena, fallbackSentinel32, reqLim, true⟩
      else
        let (a2, acc2) := subRes.arena.mkApp acc subRes.expr epoch
        if isSentinel32 acc2 then ⟨a2, fallbackSentinel32, reqLim, true⟩
        else
          blankSpineArgsRec taskLimit epoch npLo npHi
            (idx + 1) a2 acc2 rest (u32Max reqLim subRes.reqLim) (chg || subRes.changed)

/-- **Active `blankHandle = 1` Memo Canonicalizer (`canonicalizeExprForMemo`):**
Canonicalizes constant-headed applications `c.{us} a_0 ... a_{k-1}` by replacing every
`0`-bit closed visible `isProofFast` argument with `blankHandle = 1` (`depth = 1`: flat;
`depth ≥ 2`: also canonicalizes `1`-bit sub-arguments one level deep!).
NEVER blanks the root expression itself (so `inferKhm` type preservation is intact while
`defEq` / `whnf` / `inferIO` cache keys collapse all proof-irrelevant arguments!).
Zero scratch allocations if no sub-argument is blanked. -/
def canonicalizeExprForMemo (a : ConIxArena) (taskLimit epoch : UInt32)
    (depth : Nat) (e : ExprId) : BlankExprRes :=
  match depth with
  | 0 => ⟨a, e, (0 : UInt32), false⟩
  | 1 => canonicalizeExprFlat a taskLimit epoch e
  | _ + 2 =>
    if !isValidHandle32 e || e == blankHandle then ⟨a, e, (0 : UInt32), false⟩
    else if a.exprTag e != etagApp then ⟨a, e, (0 : UInt32), false⟩
    else
      let (head, args, okUnw) := collectAppSpineRevLoop a 256 e []
      if !okUnw || !isConstTag (a.exprTag head) then
        ⟨a, e, (0 : UInt32), false⟩
      else
        let (npLo, npHi) := computeCallSiteNonProofMask a head
        let res := blankSpineArgsRec taskLimit epoch npLo npHi 0 a head args (0 : UInt32) false
        if isSentinel32 res.expr then ⟨res.arena, e, (0 : UInt32), false⟩
        else if !res.changed then ⟨a, e, (0 : UInt32), false⟩
        else res

/-- Single-level constant-spine proof blanker (blanks top-level `0`-bit proof arguments of
`c.{us} a_0 ... a_{k-1}` without descending into `1`-bit sub-arguments). -/
@[inline] def canonicalizeConstSpine (a : ConIxArena) (taskLimit epoch : UInt32) (e : ExprId) :
    BlankExprRes :=
  canonicalizeExprForMemo a taskLimit epoch 1 e

/-- Result of computing a proof-blanked symmetric `DefEq` cache key. -/
structure BlankDefEqKeyRes where
  arena  : ConIxArena
  key    : UInt64
  canonA : ExprId
  canonB : ExprId
  reqLim : UInt32
  deriving Inhabited

/-- Compute a proof-blanked symmetric 60-bit `DefEq` memo key for `(aId, bId)`.
When `canonA == canonB`, the two terms are ALREADY provably `DefEq` via
`BlankRel.meet_defEq` (`DefEq.{refl, app, proofFast}`) with ZERO conversion work! -/
def packBlankedDefEqKey (a : ConIxArena) (taskLimit epoch : UInt32) (depth : Nat)
    (aId bId : ExprId) : BlankDefEqKeyRes :=
  let rA := canonicalizeExprForMemo a taskLimit epoch depth aId
  let rB := canonicalizeExprForMemo rA.arena taskLimit epoch depth bId
  let ca := rA.expr
  let cb := rB.expr
  let key := if u32Le ca cb then packPair30 ca cb else packPair30 cb ca
  ⟨rB.arena, key, ca, cb, u32Max rA.reqLim rB.reqLim⟩

/-- Specification hook: check whether two expressions collapse to the exact same handle
under `canonicalizeExprForMemo` (`O(1)` proof-irrelevant equality shortcut). -/
@[inline] def blankedHandlesEqual (a : ConIxArena) (taskLimit epoch : UInt32) (depth : Nat)
    (aId bId : ExprId) : BlankDefEqKeyRes × Bool :=
  let r := packBlankedDefEqKey a taskLimit epoch depth aId bId
  (r, r.canonA == r.canonB && isValidHandle32 r.canonA)

end Ix.ConIx
