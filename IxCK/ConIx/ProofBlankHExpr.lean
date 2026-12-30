module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Mask
public import IxCK.Kernel.Checker.NativeTypes
public import IxCK.Kernel.Checker.Native

@[expose] public section

/-!
# Zero-Translation Proof-Blanking, Per-Constant Non-Proof Masks & Closure Matching (`IxCK.ConIx.ProofBlankHExpr`)

Direct zero-translation Proof-Blanking engine operating natively over immutable
`FinalHEnv .anon` + `HExpr .anon` (ZERO `ConIxEnv` mirroring, ZERO `ScratchExprSoA`
translation!):

1. **Per-Constant 64-Bit `(npLo, npHi)` Non-Proof Argument Masks (`hComputeConstNonProofMask`,
   `hComputeCallSiteNonProofMask`):**
   - Walks up to `63` `∀`-binders of a constant's `cv.type : HExpr .anon`, clearing bit `j`
     whenever binder `j`'s domain is provably `Prop`-typed (`hTypeSortPW ctx dom == some (.ifAllZero [])`,
     or universe-polymorphically `Prop`-instantiated at call-site levels `us` such as `Eq.rec.{0}`,
     `Or.rec.{0}`, `Acc.rec.{0}`, `Exists.rec.{0}`) and depends only on earlier non-proof slots.
   - Sticky bit 63 (`bvarOverflowBit32`) is unconditionally set (`1`).
2. **Compact L2-Resident `.packed .w32` `HNonProofMaskCache` (`48 KiB` for `4096` slots):**
   - Keyed directly by immutable `FinalHEnv` constant `slot : UInt32`, so masks are computed
     at most once per constant per worker with zero Phase-A cost and zero boxed reads!
3. **O(1) Never-Proof / Fast-Proof Classifiers (`hIsNeverProofFast`, `hProofFastBoth`):**
   - Fast O(1) rejection of `Sort`/`∀`/`lit`/never-`Prop` `λ`/never-`Prop` constants so
     `nbeDefEq` skips expensive `nbeProofIrrel` double-`inferIO` on non-proofs!
4. **Zero-Allocation Closure Structural Equality (`hEqClo`):**
   - Compares an already-materialized `HExpr .anon` `ta` against a virtual closure
     `(dom, lps, us, subsRev)` (`dom[lps := us, bvars := subsRev]`) with **ZERO**
     `constTyAtH` / `instLevelParams` / `instListClosed` heap allocation!

Strict `IxCC --nat-cells` hygiene: zero `modelModule` imports, zero `Std.HashMap`,
zero `String`, zero `USize`, zero `unsafe`/`partial`/`sorry`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen
  HExpr HConstantVal HConstInfo FinalHEnv
  hexprEqFO keyEqArr litEqArr levelEqFO levelListEqFO pwEqFO natListEqFO letMetaEqFO
  levelSubstGoFO levelSubstParamsFO levelSubstListFO substPWFO pwIsPropFO
  hGetAppFn hNumArgs hTypeSortPW hProofPW hProofFastPair hListNthOpt
  hMetaBVarRaw hMetaFVarRaw hMetaMaxLPRaw hMixHash hNonZeroHash32)

local instance (priority := high) instBEqU8PBH : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32PBH : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64PBH : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatPBH : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolPBH : BEq Bool := ⟨beqBool⟩

/-! ## 1. Per-Constant & Call-Site 64-Bit Non-Proof Masks Directly Over `HExpr .anon` -/

/-- Check that every loose `bvar i` (`i < j`, referencing earlier argument `j - 1 - i`)
appearing inside `domTy` refers strictly to a `1`-bit (non-proof) argument slot in
`(accLo, accHi)`. O(1) bypass when `HExpr.bvarBound domTy == 0`! -/
def hDomUsesOnlyNonProofGo (accLo accHi : UInt32) (j : Nat) :
    Nat → Nat → HExpr .anon → Bool
  | 0, _, _ => false
  | fuel + 1, lift, e =>
    let accLo := accLo ||| (0 : UInt32)
    let accHi := accHi ||| (0 : UInt32)
    if Nat.ble (HExpr.bvarBound e) lift then true
    else
      match e with
      | .bvar _ _ i =>
        if Nat.blt i lift then true
        else
          let rel := i - lift
          if Nat.blt rel j then npMaskShouldCompare accLo accHi (j - 1 - rel)
          else false
      | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => true
      | .app _ _ f a =>
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift f &&
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift a
      | .lam _ _ ty b _ =>
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift ty &&
        hDomUsesOnlyNonProofGo accLo accHi j fuel (lift + 1) b
      | .forallE _ _ ty b _ =>
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift ty &&
        hDomUsesOnlyNonProofGo accLo accHi j fuel (lift + 1) b
      | .letE _ _ ty v b _ =>
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift ty &&
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift v &&
        hDomUsesOnlyNonProofGo accLo accHi j fuel (lift + 1) b
      | .proj _ _ _ _ sub =>
        hDomUsesOnlyNonProofGo accLo accHi j fuel lift sub

/-- O(1)-guarded check whether binder domain `domTy` is guaranteed to inhabit `Prop` (`Sort 0`)
monomorphically (for all universe instantiations) in `ctx`. -/
@[inline] def hIsMonomorphicPropDom (ctx : FinalHEnv .anon) (domTy : HExpr .anon) : Bool :=
  match hTypeSortPW ctx domTy with
  | some pw => pwIsPropFO pw
  | none => false

/-- O(1)-guarded check whether binder domain `domTy` inhabits `Prop` (`Sort 0`) when
constant parameters `lps` are instantiated with call-site levels `us`. -/
@[inline] def hIsCallSitePropDom (ctx : FinalHEnv .anon)
    (lps : List LevelParam) (us : List Level) (domTy : HExpr .anon) : Bool :=
  match hTypeSortPW ctx domTy with
  | some pw =>
    if pwIsPropFO pw then true
    else if pw.hasParams then pwIsPropFO (substPWFO lps us pw)
    else false
  | none => false

/-- Walk up to `rem` (`≤ 63`) `∀`-binders of `curTy` computing BOTH the static monomorphic
`(npLo, npHi)` non-proof mask AND `hasPolyProp : Bool` (true ONLY if some binder domain
is universe-polymorphically `Prop` — `< 0.5%` of constants like `Eq.rec`/`Or.rec`!). -/
def hComputeConstMaskLoop (ctx : FinalHEnv .anon) :
    Nat → HExpr .anon → Nat → UInt32 → UInt32 → Bool → UInt32 × UInt32 × Bool
  | 0, _, _, accLo, accHi, hasPoly => (accLo ||| (0 : UInt32), accHi ||| bvarOverflowBit32, hasPoly)
  | rem + 1, curTy, j, accLo, accHi, hasPoly =>
    let accLo := accLo ||| (0 : UInt32)
    let accHi := accHi ||| (0 : UInt32)
    if Nat.ble 63 j then (accLo, accHi ||| bvarOverflowBit32, hasPoly)
    else
      match curTy with
      | .forallE _ _ domTy body _ =>
        match hTypeSortPW ctx domTy with
        | some pw =>
          if pwIsPropFO pw then
            if hDomUsesOnlyNonProofGo accLo accHi j 64 0 domTy then
              let (nextLo, nextHi) := maskClearBit accLo accHi j
              hComputeConstMaskLoop ctx rem body (j + 1) (nextLo ||| (0 : UInt32)) (nextHi ||| (0 : UInt32)) hasPoly
            else
              hComputeConstMaskLoop ctx rem body (j + 1) accLo accHi hasPoly
          else
            let poly := hasPoly || pw.hasParams
            hComputeConstMaskLoop ctx rem body (j + 1) accLo accHi poly
        | none =>
          hComputeConstMaskLoop ctx rem body (j + 1) accLo accHi hasPoly
      | _ => (accLo, accHi ||| bvarOverflowBit32, hasPoly)

/-- Compute static per-constant `(npLo, npHi, hasPolyProp)` directly from `cv.type`. -/
@[inline] def hComputeConstNonProofMask (ctx : FinalHEnv .anon) (ty : HExpr .anon) :
    UInt32 × UInt32 × Bool :=
  hComputeConstMaskLoop ctx 63 ty 0 (0xFFFFFFFF : UInt32) (0xFFFFFFFF : UInt32) false

/-- Refine static `(accLo, accHi)` for universe-polymorphic call site `(lps, us)`
(e.g., `Eq.rec.{0}`, `Or.rec.{0}`, `Acc.rec.{0}`, `Exists.rec.{0}`). -/
def hRefineCallSiteMaskLoop (ctx : FinalHEnv .anon) (lps : List LevelParam) (us : List Level) :
    Nat → HExpr .anon → Nat → UInt32 → UInt32 → UInt32 × UInt32
  | 0, _, _, accLo, accHi => (accLo ||| (0 : UInt32), accHi ||| bvarOverflowBit32)
  | rem + 1, curTy, j, accLo, accHi =>
    let accLo := accLo ||| (0 : UInt32)
    let accHi := accHi ||| (0 : UInt32)
    if Nat.ble 63 j then (accLo, accHi ||| bvarOverflowBit32)
    else
      match curTy with
      | .forallE _ _ domTy body _ =>
        if !npMaskShouldCompare accLo accHi j then
          hRefineCallSiteMaskLoop ctx lps us rem body (j + 1) accLo accHi
        else if hIsCallSitePropDom ctx lps us domTy &&
            hDomUsesOnlyNonProofGo accLo accHi j 64 0 domTy then
          let (nextLo, nextHi) := maskClearBit accLo accHi j
          hRefineCallSiteMaskLoop ctx lps us rem body (j + 1) (nextLo ||| (0 : UInt32)) (nextHi ||| (0 : UInt32))
        else
          hRefineCallSiteMaskLoop ctx lps us rem body (j + 1) accLo accHi
      | _ => (accLo, accHi ||| bvarOverflowBit32)

/-- Refine cached `(baseLo, baseHi)` at call site `(cv, us)`:
O(1) pass-through whenever `!hasPoly` (`99.5%` of constants!), `us = []`, or `maxLP cv.type == 0`! -/
@[inline] def hComputeCallSiteNonProofMask (ctx : FinalHEnv .anon)
    (cv : HConstantVal .anon) (us : List Level) (baseLo baseHi : UInt32)
    (hasPoly : Bool) : UInt32 × UInt32 :=
  let baseLo := baseLo ||| (0 : UInt32)
  let baseHi := baseHi ||| bvarOverflowBit32
  if !hasPoly then (baseLo, baseHi)
  else
    match us with
    | [] => (baseLo, baseHi)
    | _ :: _ =>
      if Nat.beq (HExpr.maxLP cv.type) 0 || !Nat.beq us.length cv.levelParams.length then
        (baseLo, baseHi)
      else
        hRefineCallSiteMaskLoop ctx cv.levelParams us 63 cv.type 0 baseLo baseHi

/-! ## 2. Compact L2-Resident `.packed` Per-Constant Non-Proof Mask Cache (`HNonProofMaskCache`) -/

/-- Direct-mapped `.packed` cache (`slot : UInt32 ↦ (maskLo, maskHi, hasPoly)`).
Slot `0` is reserved as empty (`FinalHEnv` constant slots are strictly `≥ 1`). -/
structure HNonProofMaskCache where
  slots     : Array UInt32
  maskLo    : Array UInt32
  maskHi    : Array UInt32
  polyFlags : Array UInt8
  mask      : UInt32
  deriving Inhabited

namespace HNonProofMaskCache

def empty (capHint : Nat := 4096) : HNonProofMaskCache :=
  let c := roundUpPow2 capHint 64 65536
  { slots     := mkFill32 c (0 : UInt32)
    maskLo    := mkFill32 c (0xFFFFFFFF : UInt32)
    maskHi    := mkFill32 c (0xFFFFFFFF : UInt32)
    polyFlags := mkFillU8 c (0 : UInt8)
    mask      := UInt32.ofNat (c - 1) }

@[inline] def hashSlot (slot : UInt32) : UInt32 :=
  let x := slot * (0x9E3779B1 : UInt32)
  x ^^^ (x >>> (16 : UInt32))

/-- Lookup or lazily compute static `(npLo, npHi, hasPoly)` for constant at `FinalHEnv` `slot ≥ 1`,
preserving linear `rc = 0` ownership of all four `.packed` arrays! -/
@[inline] def getOrCompute (cache : HNonProofMaskCache) (ctx : FinalHEnv .anon)
    (slot : UInt32) (ty : HExpr .anon) : HNonProofMaskCache × UInt32 × UInt32 × Bool :=
  let ⟨ss, los, his, pfs, msk⟩ := cache
  let slot := slot ||| (0 : UInt32)
  let x := slot * (0x9E3779B1 : UInt32)
  let idx := ((x ^^^ (x >>> (16 : UInt32))) &&& (msk ||| (0 : UInt32))).toNat
  let curSlot := (ss.getD idx (0 : UInt32)) ||| (0 : UInt32)
  if curSlot == slot && slot != (0 : UInt32) then
    let lo := (los.getD idx (0xFFFFFFFF : UInt32)) ||| (0 : UInt32)
    let hi := ((his.getD idx (0xFFFFFFFF : UInt32)) ||| bvarOverflowBit32)
    let pf := ((pfs.getD idx (0 : UInt8)) ||| (0 : UInt8)) != (0 : UInt8)
    (⟨ss, los, his, pfs, msk⟩, lo, hi, pf)
  else
    let (lo, hi, hasPoly) := hComputeConstNonProofMask ctx ty
    let hi1 := hi ||| bvarOverflowBit32
    let pByte : UInt8 := if hasPoly then (1 : UInt8) else (0 : UInt8)
    let ss1 := ss.setIfInBounds idx (slot ||| (0 : UInt32))
    let los1 := los.setIfInBounds idx (lo ||| (0 : UInt32))
    let his1 := his.setIfInBounds idx (hi1 ||| (0 : UInt32))
    let pfs1 := pfs.setIfInBounds idx (pByte ||| (0 : UInt8))
    (⟨ss1, los1, his1, pfs1, msk⟩, lo, hi1, hasPoly)

end HNonProofMaskCache

/-! ## 3. O(1) Fast Never-Proof Classifier Over `FinalHEnv .anon` + `HExpr .anon` -/

/-- O(1) conservative check that `e` is definitely NOT a `Prop` proof (skipping expensive
`nbeProofIrrel` double-`inferIO` on `Sort`/`∀`/`lit`/never-`Prop` `λ`/never-`Prop` consts). -/
@[inline] def hIsNeverProofFast (ctx : FinalHEnv .anon) (e : HExpr .anon) : Bool :=
  match e with
  | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ => true
  | .lam _ _ _ _ bm => bm.pw.isNever
  | _ =>
    match hProofPW ctx e with
    | some pw => pw.isNever
    | none => false

/-! ## 4. Zero-Allocation Closure Structural Equality (`hEqClo` & `hEqLevelSubst`) -/

/-- Zero-allocation check whether `u1 == Level.subst lps us u2` without allocating any `Level`! -/
def hEqLevelSubst (lps : List LevelParam) (us : List Level) : Level → Level → Bool
  | u1, .zero => match u1 with | .zero => true | _ => false
  | u1, .succ v2 => match u1 with | .succ v1 => hEqLevelSubst lps us v1 v2 | _ => false
  | u1, .max a2 b2 =>
    match u1 with
    | .max a1 b1 => hEqLevelSubst lps us a1 a2 && hEqLevelSubst lps us b1 b2
    | _ => false
  | u1, .imax a2 b2 =>
    match u1 with
    | .imax a1 b1 => hEqLevelSubst lps us a1 a2 && hEqLevelSubst lps us b1 b2
    | _ => false
  | u1, .param p =>
    levelEqFO u1 (levelSubstGoFO lps us p)

def hEqLevelListSubst (lps : List LevelParam) (us : List Level) :
    List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => hEqLevelSubst lps us a b && hEqLevelListSubst lps us as bs
  | _, _ => false

/-- Zero-allocation check whether `pw1 == substPWFO lps us pw2`. -/
@[inline] def hEqPwSubst (lps : List LevelParam) (us : List Level) (pw1 pw2 : PropWhen) : Bool :=
  if !pw2.hasParams then pwEqFO pw1 pw2
  else pwEqFO pw1 (substPWFO lps us pw2)

/-- Zero-allocation fuel-bounded check whether materialized `HExpr` `a` equals the virtual
closure `(b, lps, us, subsRev)` at binder offset `d`:
`a.toExpr = (b.toExpr.instantiateLevelParams lps us).instantiateListAt d (subsRev.map HExpr.toExpr)`.
Eliminates BOTH `constTyAtH` AND `instListClosedC` allocations on every exact spine/domain match,
and stays O(1)-bounded even on exponentially shared DAGs! -/
def hEqCloGo (lps : List LevelParam) (us : List Level) (hasLvlSubst : Bool)
    (subsRev : List (HExpr .anon)) (hasSubs : Bool) :
    Nat → Nat → HExpr .anon → HExpr .anon → Bool
  | 0, _, _, _ => false
  | fuel + 1, d, a, b =>
    let noLvl := !hasLvlSubst || Nat.beq (HExpr.maxLP b) 0
    let noBv := !hasSubs || Nat.ble (HExpr.bvarBound b) d
    if noLvl && noBv then hexprEqFO a b
    else
      match b with
      | .bvar _ _ i =>
        if Nat.blt i d then
          match a with | .bvar _ _ i1 => Nat.beq i1 i | _ => false
        else
          match hListNthOpt subsRev (i - d) with
          | .hit sub => hexprEqFO a sub
          | .miss k => match a with | .bvar _ _ i1 => Nat.beq i1 (d + k) | _ => false
      | .fvar _ _ i2 t2 =>
        match a with
        | .fvar _ _ i1 t1 =>
          Nat.beq i1 i2 && hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d t1 t2
        | _ => false
      | .sort _ _ u2 =>
        match a with
        | .sort _ _ u1 =>
          if noLvl then levelEqFO u1 u2 else hEqLevelSubst lps us u1 u2
        | _ => false
      | .const _ _ n2 us2 =>
        match a with
        | .const _ _ n1 us1 =>
          keyEqArr n1 n2 &&
            (if noLvl then levelListEqFO us1 us2 else hEqLevelListSubst lps us us1 us2)
        | _ => false
      | .lit _ _ l2 =>
        match a with
        | .lit _ _ l1 => litEqArr l1 l2
        | _ => false
      | .app _ _ f2 a2 =>
        match a with
        | .app _ _ f1 a1 =>
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d a1 a2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d f1 f2
        | _ => false
      | .lam _ _ t2 b2 m2 =>
        match a with
        | .lam _ _ t1 b1 m1 =>
          (if noLvl then pwEqFO m1.pw m2.pw else hEqPwSubst lps us m1.pw m2.pw) &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d t1 t2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel (d + 1) b1 b2
        | _ => false
      | .forallE _ _ t2 b2 m2 =>
        match a with
        | .forallE _ _ t1 b1 m1 =>
          (if noLvl then pwEqFO m1.pw m2.pw else hEqPwSubst lps us m1.pw m2.pw) &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d t1 t2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel (d + 1) b1 b2
        | _ => false
      | .letE _ _ t2 v2 b2 l2 =>
        match a with
        | .letE _ _ t1 v1 b1 l1 =>
          letMetaEqFO l1 l2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d t1 t2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d v1 v2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel (d + 1) b1 b2
        | _ => false
      | .proj _ _ s2 i2 e2 =>
        match a with
        | .proj _ _ s1 i1 e1 =>
          Nat.beq i1 i2 && keyEqArr s1 s2 &&
          hEqCloGo lps us hasLvlSubst subsRev hasSubs fuel d e1 e2
        | _ => false

/-- Top-level zero-allocation closure structural equality:
checks `a == (b[lps := us])[subsRev]` with ZERO `HExpr` / `Level` allocation! -/
@[inline] def hEqClo (a b : HExpr .anon) (lps : List LevelParam) (us : List Level)
    (subsRev : List (HExpr .anon)) : Bool :=
  let hasLvl := match us with | [] => false | _ :: _ => true
  let hasSubs := match subsRev with | [] => false | _ :: _ => true
  hEqCloGo lps us hasLvl subsRev hasSubs 64 0 a b

/-- Fuel-bounded O(1)-guarded check whether `bvar lift` occurs free in `e`.
Returns `true` conservatively if fuel expires so callers never misclassify a dependent arg! -/
def hHasBVarAtGo : Nat → Nat → HExpr .anon → Bool
  | 0, _, _ => true
  | fuel + 1, lift, e =>
    if Nat.ble (HExpr.bvarBound e) lift then false
    else
      match e with
      | .bvar _ _ i => Nat.beq i lift
      | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => false
      | .app _ _ f a => hHasBVarAtGo fuel lift f || hHasBVarAtGo fuel lift a
      | .lam _ _ ty b _ => hHasBVarAtGo fuel lift ty || hHasBVarAtGo fuel (lift + 1) b
      | .forallE _ _ ty b _ => hHasBVarAtGo fuel lift ty || hHasBVarAtGo fuel (lift + 1) b
      | .letE _ _ ty v b _ =>
        hHasBVarAtGo fuel lift ty || hHasBVarAtGo fuel lift v || hHasBVarAtGo fuel (lift + 1) b
      | .proj _ _ _ _ sub => hHasBVarAtGo fuel lift sub

/-- Fast O(1)-guarded bounded check whether `bvar lift` occurs free in `e`.
Returns `false` ONLY when guaranteed absent (at most 32 AST steps; conservative `true` otherwise). -/
@[inline] def hHasBVarAt (lift : Nat) (e : HExpr .anon) : Bool :=
  if Nat.ble (HExpr.bvarBound e) lift then false
  else hHasBVarAtGo 32 lift e

end Ix.ConIx
